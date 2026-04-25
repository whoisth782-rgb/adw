-- conveyor and plot game server script
-- explains the reasoning behind each chunk so future edits can stay consistent

local TweenService = game:GetService("TweenService")
local RunService = game:GetService("RunService")
local ContentProvider = game:GetService("ContentProvider")
local Players = game:GetService("Players")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local Workspace = game:GetService("Workspace")

-- map references are pulled once at boot so later code never pays the WaitForChild cost
-- the conveyor is split into Start End and Middle so we can derive a flat path even when the model is rotated
local plotsFolder = Workspace:WaitForChild("Plots")
local conveyorModel = Workspace:WaitForChild("Conveyor")
local conveyorStart = conveyorModel:WaitForChild("Start")
local conveyorEnd = conveyorModel:WaitForChild("End")
local conveyorItemsFolder = conveyorModel:WaitForChild("Items")
-- Middle is the visible belt surface and we use its top face as the y plane for items
-- some maps put Middle outside the Conveyor model so we fall back to Workspace
local conveyorMiddle = conveyorModel:FindFirstChild("Middle") or Workspace:WaitForChild("Middle")
local characterTemplates = ReplicatedStorage:WaitForChild("ConveyorCharacters")

-- the index ui needs two remotes
-- a RemoteEvent for server-pushed updates whenever a new chance gets discovered
-- a RemoteFunction so a freshly joined client can pull the full list without waiting for the next event
-- we create them if missing so the script is self-contained and order of execution does not matter
local indexEvent = ReplicatedStorage:FindFirstChild("indexevent")
if not indexEvent then
	indexEvent = Instance.new("RemoteEvent")
	indexEvent.Name = "indexevent"
	indexEvent.Parent = ReplicatedStorage
end

local indexGetter = ReplicatedStorage:FindFirstChild("indexget")
if not indexGetter then
	indexGetter = Instance.new("RemoteFunction")
	indexGetter.Name = "indexget"
	indexGetter.Parent = ReplicatedStorage
end

-- single source of truth for tunables
-- centralized so designers can rebalance without hunting through the script
-- spawnInterval and minimumGap interact to prevent items from clipping into each other on the belt
-- carry offsets are in studs and tuned to the default rig height
local SETTINGS = {
	conveyorSpeed = 14,
	spawnInterval = 0.9,
	minimumGap = 1.25,
	spawnClearDistance = 20,
	maximumConveyorItems = 18,
	groundOffset = 0.02,
	promptDistance = 10,
	promptHoldTime = 0.2,
	carryHeight = 0.25,
	carryForwardOffset = 0.2,
	carryHeadGap = 0.1,
	holderCount = 10,
	walkSpeed = 0.275,
	minimumScale = 0.72,
	maximumScale = 1.9,
	rootSize = 1.25,
	storedPlotTurnDegrees = 360,
	plotSpawnDistance = 8,
	plotSpawnHeight = 5,
	holdAnimationId = "rbxassetid://75446552810985",
	walkAnimationId = "rbxassetid://77545393972111",
}

-- rarity table is ordered from most common to most rare
-- weight controls drop chance via a single weighted roll while chance is the cosmetic 1 in N shown to players
-- keeping them separate means we can adjust perceived rarity without breaking the index ui
-- scaleBonus on Celestial overrides the linear size curve because that model reads as too small at the default
local RARITIES = {
	{name = "Common", chance = 2, weight = 500, color = Color3.fromRGB(170, 170, 170), modelName = "Noob"},
	{name = "Uncommon", chance = 5, weight = 260, color = Color3.fromRGB(85, 170, 85), modelName = "Guest1337"},
	{name = "Rare", chance = 10, weight = 150, color = Color3.fromRGB(80, 145, 255), modelName = "Builderman"},
	{name = "Epic", chance = 25, weight = 90, color = Color3.fromRGB(170, 85, 255), modelName = "JohnDoe"},
	{name = "Legendary", chance = 50, weight = 50, color = Color3.fromRGB(255, 170, 0), modelName = "Chance"},
	{name = "Mythic", chance = 100, weight = 28, color = Color3.fromRGB(255, 70, 70), modelName = "TwoTime"},
	{name = "Divine", chance = 250, weight = 12, color = Color3.fromRGB(255, 255, 120), modelName = "coolkidd"},
	{name = "Celestial", chance = 500, weight = 6, color = Color3.fromRGB(120, 255, 255), modelName = "Eerie", scaleBonus = 0.9},
	{name = "Corrupt", chance = 1000, weight = 3, color = Color3.fromRGB(255, 60, 255), modelName = "1x1x1x1"},
	{name = "Infinite", chance = 2500, weight = 1, color = Color3.fromRGB(255, 215, 0), modelName = "Dusekkar"},
}

-- live state lives in module level tables instead of attributes
-- attributes replicate to clients and we want the server to keep ownership of authoritative carry state
-- using the player or item as a key avoids string lookups and survives renames
local randomizer = Random.new()
local rainbowLabels = {}
local movingTweensByItem = {}
local carriedItemByPlayer = {}
local holdTrackByPlayer = {}
-- we keep a separately cached hold track per player so respawns do not pay the LoadAnimation cost again
local cachedHoldTrackByPlayer = {}
local walkTrackByItem = {}
local collectionZones = {}
local collectionLockByPlayer = {}
local foundChancesByUserId = {}

-- precomputed lookups built from RARITIES
-- rarityIndexByTable lets us find the rarity tier in O(1) when computing scale curves
-- totalRarityWeight is summed once so the picker does not recompute it each spawn
local rarityIndexByTable = {}
local indexChanceList = {}
local totalRarityWeight = 0

for index, rarity in ipairs(RARITIES) do
	rarityIndexByTable[rarity] = index
	table.insert(indexChanceList, rarity.chance)
	totalRarityWeight += rarity.weight
end

-- some animation ids in source control end up empty or as the zero asset
-- skipping them here prevents Animator errors at runtime when the asset would never load
local function isAnimationIdUsable(assetId)
	return typeof(assetId) == "string" and assetId ~= "" and assetId ~= "rbxassetid://0"
end

-- animations are parented to the script so they share its lifetime
-- if the script gets destroyed the animations get cleaned up automatically
local function createAnimation(name, assetId)
	if not isAnimationIdUsable(assetId) then
		return nil
	end

	local animation = Instance.new("Animation")
	animation.Name = name
	animation.AnimationId = assetId
	animation.Parent = script
	return animation
end

local holdAnimation = createAnimation("hold_animation", SETTINGS.holdAnimationId)
local walkAnimation = createAnimation("walk_animation", SETTINGS.walkAnimationId)

-- preloading on a separate thread avoids blocking the main script
-- pcall guards against transient asset cdn failures which would otherwise crash boot
local function preloadAnimations()
	local animations = {}

	if holdAnimation then
		table.insert(animations, holdAnimation)
	end

	if walkAnimation then
		table.insert(animations, walkAnimation)
	end

	if #animations > 0 then
		pcall(function()
			ContentProvider:PreloadAsync(animations)
		end)
	end
end

task.spawn(preloadAnimations)

-- humanoids spawn without an Animator on the server until something asks for one
-- creating it ourselves guarantees LoadAnimation works even on freshly built models
local function getOrCreateAnimator(humanoid)
	local animator = humanoid:FindFirstChildOfClass("Animator")
	if animator then
		return animator
	end

	animator = Instance.new("Animator")
	animator.Parent = humanoid
	return animator
end

-- LoadAnimation can fail if the asset id is invalid or the humanoid is mid destroy
-- pcall keeps a single bad animation from breaking unrelated systems
local function loadTrack(humanoid, animation, priority, looped)
	if not humanoid or not animation then
		return nil
	end

	local animator = getOrCreateAnimator(humanoid)
	local ok, track = pcall(function()
		return animator:LoadAnimation(animation)
	end)

	if not ok or not track then
		return nil
	end

	track.Priority = priority
	track.Looped = looped
	return track
end

-- network ownership control matters for items that get carried
-- when an item is on the conveyor the server owns it for deterministic motion
-- when it gets picked up we hand ownership to the carrier so the carry feels lag free
local function setServerOwner(part)
	if part.Anchored then
		return
	end

	pcall(function()
		part:SetNetworkOwner(nil)
	end)
end

local function setPlayerOwner(part, player)
	if part.Anchored then
		return
	end

	pcall(function()
		part:SetNetworkOwner(player)
	end)
end

-- the index ui shows which 1 in N chances each player has personally found
-- this is per session not persistent so it lives in memory keyed by user id
-- we lazily create the table on first access so the function works for both joiners and existing players
local function getPlayerFoundTable(player)
	local userId = player.UserId
	local foundTable = foundChancesByUserId[userId]

	if foundTable then
		return foundTable
	end

	foundTable = {}
	foundChancesByUserId[userId] = foundTable
	return foundTable
end

local function sendIndexToPlayer(player)
	indexEvent:FireClient(player, getPlayerFoundTable(player))
end

-- chance is stored as a string key because some clients deserialize numeric keys oddly
-- duplicate calls are no-ops so callers do not need to track state themselves
local function markChanceFound(player, chance)
	if typeof(chance) ~= "number" then
		return
	end

	local foundTable = getPlayerFoundTable(player)
	local key = tostring(chance)

	if foundTable[key] then
		return
	end

	foundTable[key] = true
	sendIndexToPlayer(player)
end

-- table.clone prevents the client from mutating our authoritative list
-- without it a malicious or buggy client could corrupt the shared array
indexGetter.OnServerInvoke = function(player)
	return {
		list = table.clone(indexChanceList),
		found = getPlayerFoundTable(player),
	}
end

-- spawn cadence is the larger of the configured interval and the time needed for the previous biggest item to clear
-- this prevents pile-ups when a string of large rarities spawn back to back
local function getSpawnDelay()
	local biggestItemWidth = SETTINGS.maximumScale * 5
	local safeGapTime = (biggestItemWidth + SETTINGS.minimumGap) / SETTINGS.conveyorSpeed
	return math.max(SETTINGS.spawnInterval, safeGapTime)
end

-- weighted roll over the rarity table
-- a single random number compared against running sums is faster than building a flat probability table
-- the fallback to the first rarity protects against a degenerate config where all weights are zero
local function chooseRarity()
	if totalRarityWeight <= 0 then
		return RARITIES[1]
	end

	local roll = randomizer:NextNumber(0, totalRarityWeight)
	local runningWeight = 0

	for _, rarity in ipairs(RARITIES) do
		runningWeight += rarity.weight
		if roll <= runningWeight then
			return rarity
		end
	end

	return RARITIES[1]
end

-- size scales linearly across rarity index then gets bent by an exponent so middle tiers grow slower
-- the alpha is returned alongside scale because effects use it to ramp emission rates
local function getRarityScale(rarity)
	local rarityIndex = rarityIndexByTable[rarity] or 1
	local rarityCount = #RARITIES
	local alpha = 0

	if rarityCount > 1 then
		alpha = (rarityIndex - 1) / (rarityCount - 1)
	end

	alpha = alpha ^ 0.9
	local scale = SETTINGS.minimumScale + (SETTINGS.maximumScale - SETTINGS.minimumScale) * alpha
	return scale, alpha
end

-- short fade-out hides the pop that happens when a track stops cold
-- removing the entry from walkTrackByItem prevents leaks when items get destroyed mid animation
local function stopWalkTrack(item)
	local track = walkTrackByItem[item]
	if not track then
		return
	end

	track:Stop(0.1)
	walkTrackByItem[item] = nil
end

-- a warm track is one that has been loaded and pre-rolled but is currently silent
-- weight 0 and speed 0 keeps it ready to resume instantly without paying LoadAnimation latency on pickup
local function hideWarmHoldTrack(track)
	if not track then
		return
	end

	if not track.IsPlaying then
		track:Play(0, 0, 0)
	end

	track:AdjustWeight(0, 0)
	track:AdjustSpeed(0)
end

local function showWarmHoldTrack(track)
	if not track then
		return
	end

	if not track.IsPlaying then
		track:Play(0, 1, 1)
	else
		track:AdjustSpeed(1)
		track:AdjustWeight(1, 0)
	end
end

local function stopHoldTrack(player)
	local track = holdTrackByPlayer[player]
	if not track then
		return
	end

	hideWarmHoldTrack(track)
	holdTrackByPlayer[player] = nil
end

local function clearCachedHoldTrack(player)
	local track = cachedHoldTrackByPlayer[player]
	if track then
		track:Stop(0)
	end

	cachedHoldTrackByPlayer[player] = nil
end

-- walking animation runs on the conveyor item not the carrier
-- it is loaded onto the cloned humanoid inside the skin model
local function playWalkAnimation(item, model)
	local humanoid = model:FindFirstChildOfClass("Humanoid")
	local track = loadTrack(humanoid, walkAnimation, Enum.AnimationPriority.Movement, true)

	if not track then
		return
	end

	stopWalkTrack(item)
	track:Play(0.1)
	track:AdjustSpeed(SETTINGS.walkSpeed)
	walkTrackByItem[item] = track
end

-- preloading the hold track on character spawn means the first pickup of the life cycle does not stutter
-- without this the LoadAnimation call happens during the carry and clients see a brief delay
local function warmHoldAnimation(player, character)
	local humanoid = character:FindFirstChildOfClass("Humanoid") or character:WaitForChild("Humanoid", 5)
	if not humanoid then
		return
	end

	clearCachedHoldTrack(player)

	local track = loadTrack(humanoid, holdAnimation, Enum.AnimationPriority.Action, true)
	if not track then
		return
	end

	hideWarmHoldTrack(track)
	cachedHoldTrackByPlayer[player] = track
end

-- prefer the cached track but rebuild on demand if the warm one was lost to a death between spawns
local function playHoldAnimation(player)
	local character = player.Character
	if not character then
		return
	end

	local humanoid = character:FindFirstChildOfClass("Humanoid")
	local track = cachedHoldTrackByPlayer[player]

	if not track then
		track = loadTrack(humanoid, holdAnimation, Enum.AnimationPriority.Action, true)
		cachedHoldTrackByPlayer[player] = track
	end

	if not track then
		return
	end

	stopHoldTrack(player)
	showWarmHoldTrack(track)
	holdTrackByPlayer[player] = track
end

-- conveyor items move via tween and tween motion fights physics
-- making every part non-collidable and massless lets the tween drive position cleanly
-- without this rigid bodies inside the rig would push back and cause jitter
local function makeBasePartSafe(part)
	part.Anchored = false
	part.CanCollide = false
	part.CanTouch = false
	part.Massless = true
end

-- some accessories ship invisible from the avatar editor source
-- forcing transparency to zero and re-enabling decorative effects keeps the look consistent across rarities
local function showAccessoryHandle(handle)
	handle.Transparency = 0
	handle.CanCollide = false
	handle.CanTouch = false
	handle.Massless = true

	for _, child in ipairs(handle:GetDescendants()) do
		if child:IsA("Decal") or child:IsA("Texture") then
			child.Transparency = 0
		elseif child:IsA("ParticleEmitter") or child:IsA("Trail") then
			child.Enabled = true
		end
	end
end

-- some hats and hair end up transparent because the asset author hid them in studio
-- we detect by name pattern and force them visible
local function fixVisibleCharacterParts(model)
	for _, descendant in ipairs(model:GetDescendants()) do
		if descendant:IsA("Accessory") then
			local handle = descendant:FindFirstChild("Handle")
			if handle and handle:IsA("BasePart") then
				showAccessoryHandle(handle)
			end
		elseif descendant:IsA("BasePart") then
			local lowerName = string.lower(descendant.Name)
			if lowerName:find("hair") or lowerName:find("hat") then
				descendant.Transparency = 0
			end
		end
	end
end

-- when a skin model is missing we fall back to defaults that line up with the invisible cube root
-- attribute storage means downstream code does not branch on whether a skin attached
local function setDefaultItemOffsets(item)
	item:SetAttribute("labely", 3.5)
	item:SetAttribute("carryy", 2.5)
	item:SetAttribute("standy", item.Size.Y / 2)
	item:SetAttribute("holdz", SETTINGS.carryForwardOffset)
end

-- best-effort primary part lookup
-- some imported rigs forget to set PrimaryPart so we walk a fallback chain
local function getPrimaryPart(model)
	return model.PrimaryPart
		or model:FindFirstChild("HumanoidRootPart")
		or model:FindFirstChildWhichIsA("BasePart")
end

-- name display is hidden so the rarity label above is the only readable text
-- making every part safe means the rig can be welded to a moving root without physics fighting back
local function prepareCharacterModel(model)
	local humanoid = model:FindFirstChildOfClass("Humanoid")
	if humanoid then
		humanoid.DisplayDistanceType = Enum.HumanoidDisplayDistanceType.None
	end

	for _, descendant in ipairs(model:GetDescendants()) do
		if descendant:IsA("BasePart") then
			makeBasePartSafe(descendant)
		end
	end
end

-- the item is an invisible root cube and the visible character is welded to it
-- this separation lets the tween drive a single primitive instead of the whole rig
-- bounding box derived attributes feed the carry math so each model floats correctly above the head
local function attachCharacterSkin(item, rarity, scale)
	local template = characterTemplates:FindFirstChild(rarity.modelName)
	if not template or not template:IsA("Model") then
		setDefaultItemOffsets(item)
		return
	end

	local model = template:Clone()
	model.Name = "skin"
	model.Parent = item

	local primaryPart = getPrimaryPart(model)
	if not primaryPart then
		model:Destroy()
		setDefaultItemOffsets(item)
		return
	end

	model.PrimaryPart = primaryPart
	prepareCharacterModel(model)

	-- ScaleTo can fail on rigs without joints so we wrap it in pcall to keep the spawner alive
	pcall(function()
		model:ScaleTo(scale * (rarity.scaleBonus or 1))
	end)

	fixVisibleCharacterParts(model)
	model:PivotTo(item.CFrame)

	local weld = Instance.new("WeldConstraint")
	weld.Name = "skinweld"
	weld.Part0 = item
	weld.Part1 = primaryPart
	weld.Parent = item

	-- cache the post-scale dimensions so per-frame carry math does not need to recompute the bounding box
	local _, modelSize = model:GetBoundingBox()
	item:SetAttribute("labely", modelSize.Y / 2 + 1.6)
	item:SetAttribute("carryy", modelSize.Y / 2 + SETTINGS.carryHeight)
	item:SetAttribute("standy", modelSize.Y / 2)
	item:SetAttribute("holdz", math.max(SETTINGS.carryForwardOffset, modelSize.Z * 0.08))

	playWalkAnimation(item, model)
end

-- the rarity label is a billboard gui so it always faces the camera regardless of conveyor orientation
-- AlwaysOnTop lets it punch through the rig itself which would otherwise occlude it
-- MaxDistance hides labels for far away items to keep the screen readable when many spawn at once
local function addRarityLabel(item, rarity)
	local gui = Instance.new("BillboardGui")
	gui.Name = "raritybar"
	gui.Size = UDim2.new(0, 130, 0, 28)
	gui.StudsOffset = Vector3.new(0, item:GetAttribute("labely") or 4, 0)
	gui.AlwaysOnTop = true
	gui.MaxDistance = 50
	gui.Parent = item

	local textLabel = Instance.new("TextLabel")
	textLabel.Name = "text"
	textLabel.BackgroundTransparency = 1
	textLabel.BorderSizePixel = 0
	textLabel.Size = UDim2.fromScale(1, 1)
	textLabel.Font = Enum.Font.GothamBold
	textLabel.TextScaled = true
	textLabel.Text = "1 in " .. tostring(rarity.chance)
	textLabel.TextColor3 = Color3.new(1, 1, 1)
	textLabel.Parent = gui

	-- stroke gives readable contrast against bright backdrops without forcing a fully opaque background
	local stroke = Instance.new("UIStroke")
	stroke.Thickness = 1.5
	stroke.Color = Color3.new(0, 0, 0)
	stroke.Transparency = 0.35
	stroke.Parent = textLabel

	-- only the mythic threshold and above qualify for rainbow text
	-- the tier is identified by chance instead of name so renaming a rarity does not silently disable the effect
	if rarity.chance ~= 100 then
		return
	end

	rainbowLabels[textLabel] = true

	-- we listen for both Destroying and AncestryChanged because Destroying fires only on direct destroy
	-- AncestryChanged covers the case where the parent gets destroyed leaving the label orphaned
	textLabel.Destroying:Connect(function()
		rainbowLabels[textLabel] = nil
	end)

	gui.AncestryChanged:Connect(function(_, parent)
		if not parent then
			rainbowLabels[textLabel] = nil
		end
	end)
end

-- only items above the mythic threshold get the highlight and particles
-- this both performs better at scale and gives players a meaningful visual cue for valuable items
-- adornee points at the skin model when present so the outline traces the visible mesh not the invisible cube
local function addRareEffects(item, rarity, alpha)
	local skinModel = item:FindFirstChild("skin")
	local adornee = item
	local particleTarget = item

	if skinModel and skinModel:IsA("Model") then
		adornee = skinModel
		particleTarget = skinModel.PrimaryPart or item
	end

	if rarity.chance <= 100 then
		return
	end

	local highlight = Instance.new("Highlight")
	highlight.Name = "rarehighlight"
	highlight.Adornee = adornee
	highlight.FillColor = rarity.color
	highlight.OutlineColor = Color3.new(1, 1, 1)
	-- transparency floors at 0.15 so the highest tier never becomes a flat color blob
	highlight.FillTransparency = math.max(0.15, 0.35 - alpha * 0.15)
	highlight.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
	highlight.Parent = item

	local attachment = Instance.new("Attachment")
	attachment.Parent = particleTarget

	-- particle parameters scale with rarity alpha so common rares look subdued and apex tiers feel chaotic
	local emitter = Instance.new("ParticleEmitter")
	emitter.Texture = "rbxasset://textures/particles/sparkles_main.dds"
	emitter.Rate = 6 + math.floor(alpha * 12)
	emitter.Lifetime = NumberRange.new(0.45, 0.85)
	emitter.Speed = NumberRange.new(0.15, 0.45)
	emitter.RotSpeed = NumberRange.new(-40, 40)
	emitter.SpreadAngle = Vector2.new(180, 180)
	emitter.LightEmission = 1
	emitter.Size = NumberSequence.new({
		NumberSequenceKeypoint.new(0, 0.18 + alpha * 0.10),
		NumberSequenceKeypoint.new(1, 0),
	})
	emitter.Transparency = NumberSequence.new({
		NumberSequenceKeypoint.new(0, 0.1),
		NumberSequenceKeypoint.new(1, 1),
	})
	emitter.Parent = attachment

	-- second pass darkens the highlight slightly because the particles add their own light
	-- without this the rig washes out under the combined effect
	local rareHighlight = item:FindFirstChild("rarehighlight")
	if rareHighlight and rareHighlight:IsA("Highlight") then
		rareHighlight.FillTransparency = math.max(0.08, rareHighlight.FillTransparency - 0.05)
	end
end

local function getPlotTitle(player)
	return player.DisplayName .. "'s Base"
end

-- plot sign hovers above the base so far away players can spot ownership
-- distance limit of 120 is roughly two plots wide which is the longest we expect anyone to read it from
local function createPlotNameGui(basePart)
	local gui = Instance.new("BillboardGui")
	gui.Name = "plotname"
	gui.Size = UDim2.new(0, 320, 0, 60)
	gui.StudsOffset = Vector3.new(0, basePart.Size.Y / 2 + 16, 0)
	gui.AlwaysOnTop = true
	gui.MaxDistance = 120
	gui.Parent = basePart

	local textLabel = Instance.new("TextLabel")
	textLabel.Name = "text"
	textLabel.BackgroundTransparency = 1
	textLabel.BorderSizePixel = 0
	textLabel.Size = UDim2.fromScale(1, 1)
	textLabel.Font = Enum.Font.GothamBold
	textLabel.TextScaled = true
	textLabel.TextColor3 = Color3.new(1, 1, 1)
	textLabel.Parent = gui

	local stroke = Instance.new("UIStroke")
	stroke.Thickness = 2
	stroke.Color = Color3.new(0, 0, 0)
	stroke.Transparency = 0.2
	stroke.Parent = textLabel

	return gui
end

-- the sign is created lazily on first write so existing scenes do not need a builder pass
-- we look up by gui name to allow the artist to predefine a styled sign in studio
local function setPlotSign(plotModel, textValue)
	local basePart = plotModel:FindFirstChild("Part")
	if not basePart or not basePart:IsA("BasePart") then
		return
	end

	local gui = basePart:FindFirstChild("plotname") or createPlotNameGui(basePart)
	local textLabel = gui:FindFirstChild("text")
	if textLabel and textLabel:IsA("TextLabel") then
		textLabel.Text = textValue
	end
end

-- positional helpers used by the plot sorter
-- falling back to GetPivot keeps the logic working even when a plot has no Part child
local function getPlotSortPosition(plotModel)
	local basePart = plotModel:FindFirstChild("Part")
	if basePart and basePart:IsA("BasePart") then
		return basePart.Position
	end

	return plotModel:GetPivot().Position
end

-- the integer in the plot name is the artist-defined ordering
-- math.huge as fallback pushes unnumbered plots to the end of the sort
local function getPlotNumber(plotModel)
	return tonumber(string.match(plotModel.Name, "%d+")) or math.huge
end

-- center x is the midpoint between the leftmost and rightmost plots
-- using actual positions instead of a hardcoded value lets the script handle reflowed maps
local function getPlotCenterX()
	local lowestX = math.huge
	local highestX = -math.huge

	for _, plotModel in ipairs(plotsFolder:GetChildren()) do
		local x = getPlotSortPosition(plotModel).X
		lowestX = math.min(lowestX, x)
		highestX = math.max(highestX, x)
	end

	if lowestX == math.huge or highestX == -math.huge then
		return 0
	end

	return (lowestX + highestX) * 0.5
end

local function isLeftSidePlot(plotModel)
	return getPlotSortPosition(plotModel).X < getPlotCenterX()
end

-- plots get assigned to joiners in a stable order so plot one always fills first
-- left side wins ties so two players who join simultaneously land on opposite ends of the room rather than adjacent
-- name fallback at the end of the comparator guarantees a strict total order so table.sort behaves
local function getSortedPlots()
	local plots = plotsFolder:GetChildren()

	table.sort(plots, function(leftPlot, rightPlot)
		local leftSide = isLeftSidePlot(leftPlot)
		local rightSide = isLeftSidePlot(rightPlot)

		if leftSide ~= rightSide then
			return leftSide
		end

		local leftNumber = getPlotNumber(leftPlot)
		local rightNumber = getPlotNumber(rightPlot)

		if leftNumber ~= rightNumber then
			return leftNumber < rightNumber
		end

		return leftPlot.Name < rightPlot.Name
	end)

	return plots
end

local function getOwnedPlot(player)
	for _, plotModel in ipairs(getSortedPlots()) do
		if plotModel:GetAttribute("owner") == player.UserId then
			return plotModel
		end
	end

	return nil
end

-- holders are storage slots inside a plot
-- numeric names give us a deterministic fill order which matters because the artist sometimes lays them out non-linearly
local function getSortedHolders(plotModel)
	local holdersFolder = plotModel:FindFirstChild("Holders")
	if not holdersFolder then
		return {}
	end

	local holders = {}
	for _, child in ipairs(holdersFolder:GetChildren()) do
		if child:IsA("BasePart") and child:GetAttribute("holder") then
			table.insert(holders, child)
		end
	end

	table.sort(holders, function(left, right)
		return (tonumber(left.Name) or math.huge) < (tonumber(right.Name) or math.huge)
	end)

	return holders
end

local function findOpenHolder(plotModel)
	for _, holder in ipairs(getSortedHolders(plotModel)) do
		if not holder:GetAttribute("full") then
			return holder
		end
	end

	return nil
end

-- canceling the tween before any state change avoids a race where the tween completes and destroys the item under us
local function cancelItemTween(item)
	local tween = movingTweensByItem[item]
	if not tween then
		return
	end

	tween:Cancel()
	movingTweensByItem[item] = nil
end

local function removeCarryWeld(item)
	local weld = item:FindFirstChild("hold")
	if weld then
		weld:Destroy()
	end
end

-- disabling rather than destroying the prompt avoids reallocating it during stealing chains
local function hidePrompt(item)
	local prompt = item:FindFirstChildOfClass("ProximityPrompt")
	if prompt then
		prompt.Enabled = false
	end
end

-- death drop path
-- the carried item is destroyed rather than dropped because spawning a physical item under a corpse caused exploit chains
local function releaseCarriedItem(player)
	local item = carriedItemByPlayer[player]
	if not item then
		stopHoldTrack(player)
		return
	end

	carriedItemByPlayer[player] = nil
	removeCarryWeld(item)
	stopWalkTrack(item)
	stopHoldTrack(player)

	if item.Parent then
		item:Destroy()
	end
end

-- successful storage moves the item from the carrier to the first open slot in their plot
-- attributes flip to mark it stored and the network owner is reset to the server because no player should authorize over plot props
-- the 360 degree rotation is mostly a noop math wise but the artist uses it as an anchor point for follow-up animations
local function storeCarriedItem(player)
	local item = carriedItemByPlayer[player]
	if not item then
		return
	end

	local plotModel = getOwnedPlot(player)
	if not plotModel then
		return
	end

	local holder = findOpenHolder(plotModel)
	if not holder then
		return
	end

	local holdersFolder = plotModel:FindFirstChild("Holders")
	if not holdersFolder then
		return
	end

	carriedItemByPlayer[player] = nil
	removeCarryWeld(item)
	stopWalkTrack(item)
	stopHoldTrack(player)

	item:SetAttribute("held", false)
	item:SetAttribute("owner", 0)
	item:SetAttribute("stored", true)
	item.Parent = holdersFolder
	item.Anchored = true
	item.CanCollide = false
	item.CanTouch = false
	item.Massless = true
	setServerOwner(item)

	local standHeight = item:GetAttribute("standy") or item.Size.Y / 2
	local yOffset = holder.Size.Y / 2 + standHeight
	item.CFrame = holder.CFrame * CFrame.new(0, yOffset, 0) * CFrame.Angles(0, math.rad(SETTINGS.storedPlotTurnDegrees), 0)

	holder:SetAttribute("full", true)
	holder:SetAttribute("item", item.Name)
	hidePrompt(item)
end

-- the collect zone is a touched part on the player's own plot
-- we look up the plot from the player rather than tagging the zone so unowned plots cannot accept stores from passers-by
-- the small lock window prevents double-store from a single touch event firing twice
local function handleCollectTouch(zonePart, hitPart)
	local character = hitPart:FindFirstAncestorOfClass("Model")
	if not character then
		return
	end

	local player = Players:GetPlayerFromCharacter(character)
	if not player then
		return
	end

	local plotModel = getOwnedPlot(player)
	if not plotModel then
		return
	end

	if zonePart ~= plotModel:FindFirstChild("CollectZone") then
		return
	end

	if collectionLockByPlayer[player] then
		return
	end

	collectionLockByPlayer[player] = true
	storeCarriedItem(player)

	task.delay(0.2, function()
		collectionLockByPlayer[player] = nil
	end)
end

-- the connect set tracks zones we already wired so repeated prepare calls do not stack callbacks
local function connectCollectZone(plotModel)
	local zonePart = plotModel:FindFirstChild("CollectZone")
	if not zonePart or not zonePart:IsA("BasePart") then
		return
	end

	if collectionZones[zonePart] then
		return
	end

	collectionZones[zonePart] = true
	zonePart.Touched:Connect(function(hitPart)
		handleCollectTouch(zonePart, hitPart)
	end)
end

-- when a plot becomes unclaimed we wipe out non holder children and reset holder attributes
-- holders themselves are preserved because they are part of the static map geometry
local function clearPlotItems(plotModel)
	local holdersFolder = plotModel:FindFirstChild("Holders")
	if not holdersFolder then
		return
	end

	for _, child in ipairs(holdersFolder:GetChildren()) do
		if child:IsA("BasePart") and child:GetAttribute("holder") then
			child:SetAttribute("full", false)
			child:SetAttribute("item", "")
		elseif child:IsA("BasePart") then
			child:Destroy()
		end
	end
end

-- claim happens at PlayerAdded but also runs again on respawn in case a plot freed up
-- the early return prevents a player from owning two plots if claimPlot fires twice for any reason
local function claimPlot(player)
	if getOwnedPlot(player) then
		return
	end

	for _, plotModel in ipairs(getSortedPlots()) do
		local owner = plotModel:GetAttribute("owner")
		if owner == nil or owner == 0 then
			plotModel:SetAttribute("owner", player.UserId)
			setPlotSign(plotModel, getPlotTitle(player))
			return
		end
	end
end

local function getPlotBasePart(plotModel)
	local basePart = plotModel:FindFirstChild("Part")
	if basePart and basePart:IsA("BasePart") then
		return basePart
	end

	return plotModel.PrimaryPart or plotModel:FindFirstChildWhichIsA("BasePart", true)
end

-- artists place spawn1 spawn2 etc as placement helpers in workspace
-- finding by name keeps the data driven workflow without forcing a parent under each plot
local function findNumberedSpawnMarker(plotModel)
	local plotNumber = getPlotNumber(plotModel)
	if plotNumber == math.huge then
		return nil
	end

	local wantedName = "spawn" .. tostring(plotNumber)
	for _, child in ipairs(Workspace:GetChildren()) do
		if child:IsA("BasePart") and string.lower(child.Name) == wantedName then
			return child
		end
	end

	return nil
end

-- spawn cframe prefers an explicit marker because that lets the level designer override placement
-- when no marker exists we project from the base toward the room center so the player faces inward
-- the magnitude check guards a degenerate map where the plot sits at the exact center point
local function getPlotSpawnCFrame(plotModel)
	local basePart = getPlotBasePart(plotModel)
	local marker = findNumberedSpawnMarker(plotModel)

	if marker then
		local spawnPosition = marker.Position + Vector3.new(0, marker.Size.Y * 0.5 + SETTINGS.plotSpawnHeight, 0)
		local lookAtPosition = basePart and basePart.Position or (marker.Position + marker.CFrame.LookVector)
		return CFrame.lookAt(spawnPosition, Vector3.new(lookAtPosition.X, spawnPosition.Y, lookAtPosition.Z))
	end

	local baseCFrame = basePart and basePart.CFrame or plotModel:GetPivot()
	local baseSize = basePart and basePart.Size or Vector3.new(16, 4, 16)
	local centerX = getPlotCenterX()
	local basePosition = baseCFrame.Position
	local directionToRoom = Vector3.new(centerX - basePosition.X, 0, 0)

	if directionToRoom.Magnitude <= 0.001 then
		directionToRoom = Vector3.new(0, 0, -1)
	else
		directionToRoom = directionToRoom.Unit
	end

	local edgeDistance = math.abs(directionToRoom.X) > 0 and baseSize.X * 0.5 or baseSize.Z * 0.5
	local spawnPosition = basePosition + directionToRoom * (edgeDistance + SETTINGS.plotSpawnDistance)
	spawnPosition = Vector3.new(spawnPosition.X, basePosition.Y + baseSize.Y * 0.5 + SETTINGS.plotSpawnHeight, spawnPosition.Z)

	return CFrame.lookAt(spawnPosition, Vector3.new(basePosition.X, spawnPosition.Y, basePosition.Z))
end

-- a hidden non collidable spawn location lets us point player.RespawnLocation at it without the part itself being visible
-- the y offset of -3 buries the platform under the marker since respawn nudges the character upward by the marker size
local function ensurePlotSpawnPoint(plotModel)
	local spawnPoint = plotModel:FindFirstChild("FrontSpawn")
	if not spawnPoint then
		spawnPoint = Instance.new("SpawnLocation")
		spawnPoint.Name = "FrontSpawn"
		spawnPoint.Size = Vector3.new(6, 1, 6)
		spawnPoint.Anchored = true
		spawnPoint.CanCollide = false
		spawnPoint.CanTouch = false
		spawnPoint.CanQuery = false
		spawnPoint.Transparency = 1
		spawnPoint.Neutral = true
		spawnPoint.AllowTeamChangeOnTouch = false
		spawnPoint.Parent = plotModel
	end

	local marker = findNumberedSpawnMarker(plotModel)
	if marker then
		spawnPoint.CFrame = marker.CFrame
		spawnPoint.Size = marker.Size
	else
		local spawnCFrame = getPlotSpawnCFrame(plotModel)
		spawnPoint.CFrame = spawnCFrame * CFrame.new(0, -3, 0)
	end

	return spawnPoint
end

local function assignRespawnToPlot(player)
	local plotModel = getOwnedPlot(player)
	if plotModel then
		player.RespawnLocation = ensurePlotSpawnPoint(plotModel)
	end
end

-- teleport on character add so the player lands at their plot even when respawn location takes a frame to apply
-- velocities are zeroed because residual motion from the death animation can launch a freshly placed character
local function moveCharacterToPlotFront(player, character)
	local plotModel = getOwnedPlot(player)
	if not plotModel then
		return
	end

	local humanoid = character:FindFirstChildOfClass("Humanoid") or character:WaitForChild("Humanoid", 5)
	local rootPart = character:FindFirstChild("HumanoidRootPart") or character:WaitForChild("HumanoidRootPart", 5)

	if not humanoid or not rootPart then
		return
	end

	humanoid.Sit = false
	rootPart.AssemblyLinearVelocity = Vector3.zero
	rootPart.AssemblyAngularVelocity = Vector3.zero
	rootPart.CFrame = getPlotSpawnCFrame(plotModel)
end

-- task.defer pushes the move to the end of the current resumption cycle
-- this lets engine spawn logic finish before we override the position avoiding a tug of war
local function spawnPlayerAtAssignedBase(player, character)
	task.defer(function()
		if character and character.Parent then
			moveCharacterToPlotFront(player, character)
		end
	end)
end

-- holder attributes drive the logic everywhere else
-- defaulting them here means an artist can drop in a new holder and have it work without manually setting attributes
local function prepareHolder(holder)
	holder.Anchored = true
	holder.CanCollide = false
	holder:SetAttribute("holder", true)

	if holder:GetAttribute("full") == nil then
		holder:SetAttribute("full", false)
	end

	if holder:GetAttribute("item") == nil then
		holder:SetAttribute("item", "")
	end
end

-- collect zone properties are forced because studio defaults often leave CanQuery off which breaks Touched
local function prepareCollectZone(plotModel)
	local zonePart = plotModel:FindFirstChild("CollectZone")
	if not zonePart or not zonePart:IsA("BasePart") then
		return
	end

	zonePart.Anchored = true
	zonePart.CanCollide = false
	zonePart.CanTouch = true
	zonePart.CanQuery = true
	zonePart.Transparency = 1
end

-- if the plot has a stale owner attribute we still try to set the right sign
-- attribute persistence between sessions is what makes this branch necessary
local function preparePlotSign(plotModel)
	local owner = plotModel:GetAttribute("owner") or 0
	if owner == 0 then
		setPlotSign(plotModel, "Unclaimed Base")
		return
	end

	local player = Players:GetPlayerByUserId(owner)
	if player then
		setPlotSign(plotModel, getPlotTitle(player))
		return
	end

	setPlotSign(plotModel, "Claimed Base")
end

-- runs once per plot at boot and again on ChildAdded
-- ordering matters here because connectCollectZone reads attributes set earlier in this function
local function preparePlot(plotModel)
	if plotModel:GetAttribute("owner") == nil then
		plotModel:SetAttribute("owner", 0)
	end

	prepareCollectZone(plotModel)

	local holdersFolder = plotModel:FindFirstChild("Holders")
	if holdersFolder then
		for index = 1, SETTINGS.holderCount do
			local holder = holdersFolder:FindFirstChild(tostring(index))
			if holder and holder:IsA("BasePart") then
				prepareHolder(holder)
			end
		end
	end

	preparePlotSign(plotModel)
	ensurePlotSpawnPoint(plotModel)
	connectCollectZone(plotModel)
end

-- pickup gating combines several invariants so a single false short circuits the whole carry path
-- splitting these into one function keeps carryItem readable and gives us a single place to add new rules
local function canCarryItem(player, item)
	if carriedItemByPlayer[player] then
		return false
	end

	if not item or not item.Parent then
		return false
	end

	if item:GetAttribute("held") or item:GetAttribute("stored") then
		return false
	end

	local character = player.Character
	if not character then
		return false
	end

	local head = character:FindFirstChild("Head")
	local rootPart = character:FindFirstChild("HumanoidRootPart")
	local humanoid = character:FindFirstChildOfClass("Humanoid")
	if not head or not rootPart or not humanoid or humanoid.Health <= 0 then
		return false
	end

	return true
end

-- the carried position is computed in root part local space so it stays correct even on rotated rigs
-- using the head as a reference instead of a fixed offset handles non standard rigs with tall or short heads
local function getAboveHeadCarryCFrame(character, item)
	local head = character:FindFirstChild("Head")
	local rootPart = character:FindFirstChild("HumanoidRootPart")

	if not head or not rootPart then
		return nil
	end

	local rootToHead = rootPart.CFrame:PointToObjectSpace(head.Position)
	local itemLift = item:GetAttribute("carryy") or (item.Size.Y / 2 + SETTINGS.carryHeight)
	local yOffset = rootToHead.Y + head.Size.Y * 0.5 + SETTINGS.carryHeadGap + itemLift

	return rootPart.CFrame * CFrame.new(rootToHead.X, yOffset, rootToHead.Z), rootPart
end

-- pickup transitions the item from belt-state to carry-state in a strict order
-- we hide the prompt first so a quick second tap during the transition cannot fire a duplicate triggered event
-- only after the visuals are clean do we mark the chance found because that broadcasts to the client
local function carryItem(player, item)
	if not canCarryItem(player, item) then
		return
	end

	local character = player.Character
	if not character then
		return
	end

	local carryCFrame, rootPart = getAboveHeadCarryCFrame(character, item)
	if not carryCFrame or not rootPart then
		return
	end

	hidePrompt(item)
	cancelItemTween(item)
	stopWalkTrack(item)

	item:SetAttribute("held", true)
	item:SetAttribute("owner", player.UserId)
	item:SetAttribute("stored", false)

	local chance = item:GetAttribute("ChanceDenominator")
	if chance then
		markChanceFound(player, chance)
	end

	-- weld constraint binds the item to the root part so engine-level character movement carries it for us
	-- we do not need to update the item every frame because the constraint propagates through the physics step
	item.Anchored = false
	item.CanCollide = false
	item.CanTouch = false
	item.Massless = true
	item.AssemblyLinearVelocity = Vector3.zero
	item.AssemblyAngularVelocity = Vector3.zero
	setPlayerOwner(item, player)

	item.CFrame = carryCFrame

	local weld = Instance.new("WeldConstraint")
	weld.Name = "hold"
	weld.Part0 = item
	weld.Part1 = rootPart
	weld.Parent = item

	-- reparent into the character so streaming keeps them together for far away observers
	item.Parent = character
	carriedItemByPlayer[player] = item
	playHoldAnimation(player)
end

-- destroying an item asynchronously can leave dangling references in the carry table
-- this cleanup pass walks every entry because the item no longer has a back pointer to its carrier
local function removeItemFromCarryTables(item)
	for player, heldItem in pairs(carriedItemByPlayer) do
		if heldItem == item then
			carriedItemByPlayer[player] = nil
			stopHoldTrack(player)
		end
	end
end

-- pickup prompt is bound here instead of inline so destroy logic can stay in one place
-- Destroying covers all the cleanup paths regardless of why the item left the world
local function bindPickupPrompt(item)
	local prompt = Instance.new("ProximityPrompt")
	prompt.ActionText = "Steal"
	prompt.ObjectText = "1 in " .. tostring(item:GetAttribute("ChanceDenominator") or 0)
	prompt.HoldDuration = SETTINGS.promptHoldTime
	prompt.MaxActivationDistance = SETTINGS.promptDistance
	prompt.RequiresLineOfSight = false
	prompt.Parent = item

	prompt.Triggered:Connect(function(player)
		carryItem(player, item)
	end)

	item.Destroying:Connect(function()
		cancelItemTween(item)
		stopWalkTrack(item)
		removeItemFromCarryTables(item)
		rainbowLabels[item] = nil
	end)
end

-- one factory builds the entire item including visuals prompts and effects
-- the invisible cube root keeps the moving collider geometry constant which simplifies belt math regardless of rarity
local function createConveyorItem()
	local rarity = chooseRarity()
	local scale, alpha = getRarityScale(rarity)

	local item = Instance.new("Part")
	item.Name = rarity.name .. "_Item"
	item.Size = Vector3.new(SETTINGS.rootSize, SETTINGS.rootSize, SETTINGS.rootSize)
	item.Anchored = true
	item.CanCollide = false
	item.CanTouch = true
	item.CanQuery = true
	item.CastShadow = false
	item.Transparency = 1
	item.TopSurface = Enum.SurfaceType.Smooth
	item.BottomSurface = Enum.SurfaceType.Smooth
	item.Parent = conveyorItemsFolder

	-- attributes replicate to the client so ui scripts and the index can read rarity without a remote round trip
	item:SetAttribute("RarityName", rarity.name)
	item:SetAttribute("ChanceDenominator", rarity.chance)
	item:SetAttribute("IsGlowing", rarity.chance > 100)
	item:SetAttribute("held", false)
	item:SetAttribute("owner", 0)
	item:SetAttribute("stored", false)

	attachCharacterSkin(item, rarity, scale)
	addRarityLabel(item, rarity)
	addRareEffects(item, rarity, alpha)
	bindPickupPrompt(item)

	return item
end

-- conveyor direction is computed in the xz plane so a slightly tilted belt does not produce a vertical drift
-- the unit length flat vector is reused by both spawn and travel paths so they always agree on what forward means
local function getConveyorFlatDirection()
	local flatDirection = Vector3.new(conveyorEnd.Position.X - conveyorStart.Position.X, 0, conveyorEnd.Position.Z - conveyorStart.Position.Z)

	if flatDirection.Magnitude <= 0.001 then
		return Vector3.new(0, 0, -1)
	end

	return flatDirection.Unit
end

-- distance is signed projection along the belt
-- negative values mean the item is behind the spawn point which can happen briefly during pickup releases
local function getItemDistanceFromStart(item)
	local offset = item.Position - conveyorStart.Position
	return offset:Dot(getConveyorFlatDirection())
end

-- spawn pacing checks the live state of the belt rather than relying on a timer alone
-- if a player picks an item up right at the start a new spawn would clip into their character so we wait
local function isConveyorStartClear()
	for _, item in ipairs(conveyorItemsFolder:GetChildren()) do
		if item:IsA("BasePart") and not item:GetAttribute("held") and not item:GetAttribute("stored") then
			local distanceFromStart = getItemDistanceFromStart(item)
			if distanceFromStart >= -2 and distanceFromStart < SETTINGS.spawnClearDistance then
				return false
			end
		end
	end

	return true
end

-- path goes from start cframe to end cframe at a y above the belt surface
-- we look down the flat direction so the item rotation matches travel direction even on rotated belts
local function getConveyorPath(item)
	local topY = conveyorMiddle.Position.Y + conveyorMiddle.Size.Y / 2
	local itemY = topY + (item:GetAttribute("standy") or item.Size.Y / 2) + SETTINGS.groundOffset

	local startPosition = Vector3.new(conveyorStart.Position.X, itemY, conveyorStart.Position.Z)
	local endPosition = Vector3.new(conveyorEnd.Position.X, itemY, conveyorEnd.Position.Z)
	local flatDirection = getConveyorFlatDirection()

	local startCFrame = CFrame.lookAt(startPosition, startPosition + flatDirection)
	local endCFrame = CFrame.lookAt(endPosition, endPosition + flatDirection)
	local distance = (endPosition - startPosition).Magnitude

	return startCFrame, endCFrame, distance
end

-- a single linear tween moves the item from start to end
-- using TweenService instead of Heartbeat math means we get smoother interpolation on the client via replication
-- the completion handler destroys items that reached the end naturally but ignores cancellations from pickup
local function moveItemAcrossConveyor(item)
	local startCFrame, endCFrame, distance = getConveyorPath(item)
	item.CFrame = startCFrame

	local travelTime = distance / SETTINGS.conveyorSpeed
	local tween = TweenService:Create(
		item,
		TweenInfo.new(travelTime, Enum.EasingStyle.Linear),
		{CFrame = endCFrame}
	)

	movingTweensByItem[item] = tween

	tween.Completed:Connect(function(state)
		if movingTweensByItem[item] == tween then
			movingTweensByItem[item] = nil
		end

		if state ~= Enum.PlaybackState.Completed then
			return
		end

		if item and item.Parent == conveyorItemsFolder then
			item:Destroy()
		end
	end)

	tween:Play()
end

-- character setup runs on every spawn not just the first
-- death handler triggers the drop path because survivors should not get to keep their loot through respawns
local function setupCharacterCleanup(player, character)
	stopHoldTrack(player)
	warmHoldAnimation(player, character)

	local humanoid = character:WaitForChild("Humanoid")
	humanoid.Died:Connect(function()
		releaseCarriedItem(player)
	end)
end

-- bootstraps everything per player
-- found table is touched first to ensure the index has a record before any chance discovery
-- claim and respawn assignment must run before CharacterAdded fires so the first spawn lands on the right plot
local function setupPlayer(player)
	getPlayerFoundTable(player)
	claimPlot(player)
	assignRespawnToPlot(player)

	player.CharacterAdded:Connect(function(character)
		setupCharacterCleanup(player, character)
		spawnPlayerAtAssignedBase(player, character)
	end)

	if player.Character then
		setupCharacterCleanup(player, player.Character)
		spawnPlayerAtAssignedBase(player, player.Character)
	end
end

-- on leave we wipe ownership and items so the next joiner starts with a clean plot
-- iterating over all plots covers the unlikely case where a player ended up tagged on more than one
local function releasePlayerPlot(player)
	for _, plotModel in ipairs(getSortedPlots()) do
		if plotModel:GetAttribute("owner") == player.UserId then
			clearPlotItems(plotModel)
			plotModel:SetAttribute("owner", 0)
			setPlotSign(plotModel, "Unclaimed Base")
		end
	end
end

-- rainbow label color cycles using os clock so all labels stay in sync regardless of when they were created
-- HSV with full saturation and value gives the loudest possible color which is the intended look for top tier
-- gc pass inside the loop catches labels orphaned without firing destroying for whatever reason
local function updateRainbowLabels()
	local hue = (os.clock() * 0.25) % 1

	for textLabel in pairs(rainbowLabels) do
		if textLabel and textLabel.Parent then
			textLabel.TextColor3 = Color3.fromHSV(hue, 1, 1)
		else
			rainbowLabels[textLabel] = nil
		end
	end
end

local function prepareExistingPlots()
	for _, plotModel in ipairs(getSortedPlots()) do
		preparePlot(plotModel)
	end
end

-- spawner loop is a long running task instead of a Heartbeat connection
-- task.wait between spawns lets us back off when the conveyor is full without doing useless per-frame checks
-- guard on script.Parent ends the loop cleanly when the script is removed during shutdown
local function runConveyorSpawner()
	while script.Parent do
		if #conveyorItemsFolder:GetChildren() < SETTINGS.maximumConveyorItems and isConveyorStartClear() then
			local item = createConveyorItem()
			moveItemAcrossConveyor(item)
		end

		task.wait(getSpawnDelay())
	end
end

-- boot order
-- prepare existing plots before listening for new ones so the initial pass and runtime adds use the same code path
-- player wiring connects after plots are ready so claim has a sorted list to walk
prepareExistingPlots()

plotsFolder.ChildAdded:Connect(function(plotModel)
	task.defer(preparePlot, plotModel)
end)

for _, player in ipairs(Players:GetPlayers()) do
	setupPlayer(player)
end

Players.PlayerAdded:Connect(setupPlayer)

-- leave handler does cleanup in dependency order
-- carry release must happen before plot release because the carried item lives under the character which leaves with the player
Players.PlayerRemoving:Connect(function(player)
	releaseCarriedItem(player)
	releasePlayerPlot(player)
	clearCachedHoldTrack(player)
	player.RespawnLocation = nil
	foundChancesByUserId[player.UserId] = nil
	collectionLockByPlayer[player] = nil
end)

RunService.Heartbeat:Connect(updateRainbowLabels)

task.spawn(runConveyorSpawner)