module

public import FabCards.PEN.Meta
public import FabCards.OUT
public import FabCards.MPW
public import FabCards.DTD
public import FabCards.WTR
public import FabCards.SUP
public import FabCards.MON
public import FabCards.ELE
public import FabCards.FST
public import FabCards.DYN
public import FabCards.ARC
public import FabCards.MST
public import FabCards.HVY
public import FabCards.TCC
public import FabCards.EVO
public import FabCards.ROS

@[expose] public section

namespace FabCards.PEN

open Fab FabCards.PEN.Meta

/-- Create the printed number of Embodiments of Earth. -/
def oathOfOak (card : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard card [] (some { body := .prim (.createToken .controller ELE.ELE_109.id count) })

/-- Oath of Oak, red. -/
def PEN_219_R : CardDef := { oathOfOak PEN_219_R_meta 3 with status := .full }

/-- Oath of Oak, yellow. -/
def PEN_220_Y : CardDef := { oathOfOak PEN_220_Y_meta 2 with status := .full }

/-- Oath of Oak, blue. -/
def PEN_221_B : CardDef := { oathOfOak PEN_221_B_meta 1 with status := .full }

/-- Each part of Sprout Strength creates a separate bonus for the next attack. -/
def sproutStrength (card : CardDef) (count : Nat) : CardDef :=
  let grant := Effect.grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn
  WTR.draftCard card [] (some { body := .seqL (List.replicate count grant) })

/-- Sprout Strength, red. -/
def PEN_222_R : CardDef := { sproutStrength PEN_222_R_meta 3 with status := .full }

/-- Sprout Strength, yellow. -/
def PEN_223_Y : CardDef := { sproutStrength PEN_223_Y_meta 2 with status := .full }

/-- Sprout Strength, blue. -/
def PEN_224_B : CardDef := { sproutStrength PEN_224_B_meta 1 with status := .full }

/-- A Future Sight creates the printed number of Sigils of Fate. -/
def futureSight (card : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard card [] (some { body := .prim (.createToken .controller PEN_120_meta.id count) })

/-- Future Sight, red. -/
def PEN_117_R : CardDef := { futureSight PEN_117_R_meta 3 with status := .full }

/-- Future Sight, yellow. -/
def PEN_118_Y : CardDef := { futureSight PEN_118_Y_meta 2 with status := .full }

/-- Future Sight, blue. -/
def PEN_119_B : CardDef := { futureSight PEN_119_B_meta 1 with status := .full }

/-- Sigil of Fate expires when the controller's action phase starts. It opts when it leaves. -/
def PEN_120 : CardDef := { WTR.draftCard PEN_120_meta [
  .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) },
  .triggered .onLeaveArena false none none { body := .prim (.opt .controller 1) }]
  with status := .full }

/-- Shamanic Shinbones has Arcane Barrier 1. -/
def PEN_005 : CardDef := { PEN_005_meta with status := .full }

/-- Enclosed Firemind has Arcane Barrier 1. -/
def PEN_016 : CardDef := { PEN_016_meta with status := .full }

/-- Heart Wrencher, red, uses the standard Boost rules. -/
def PEN_075_R : CardDef := { PEN_075_R_meta with status := .full }

/-- Heart Wrencher, yellow, uses the standard Boost rules. -/
def PEN_076_Y : CardDef := { PEN_076_Y_meta with status := .full }

/-- Heart Wrencher, blue, uses the standard Boost rules. -/
def PEN_077_B : CardDef := { PEN_077_B_meta with status := .full }

/-- Helm of Might and Magic has Blade Break and Spellvoid 1. -/
def PEN_093 : CardDef := { PEN_093_meta with status := .full }

/-- Aetherstorm Wellingtons has Arcane Barrier 2. -/
def PEN_110 : CardDef := { PEN_110_meta with status := .full }

/-- Reckless Arithmetic adds the result of a six-sided die roll to its power. -/
def PEN_006_B : CardDef := { WTR.draftCard PEN_006_B_meta [.triggered .onAttack false none none {
    body := .rollDie6 ⟨0⟩ .nil (.grant .self_ (.addPower (.varVal ⟨0⟩)) .thisChainLink) }]
  with status := .full }

/-- Blunten makes the attacking hero choose a discard when defending a weapon attack. -/
def PEN_049_Y : CardDef := { WTR.draftCard PEN_049_Y_meta [
    .triggered .onDefend false none (some .defendingWeaponAttack) {
      body := .prim (.discardChoice .attackingHero .any (.const 1)) }]
  with status := .full }

/-- Song of Larinkmorth White creates a Frostbite for each other living hero. -/
def PEN_150_B : CardDef := { WTR.draftCard PEN_150_B_meta [] (some {
    body := .prim (.createTokenForEachHero ELE.ELE_111.id false) })
  with status := .full }

/-- mBrio Base Walkers use the standard Quell 1 prevention. -/
def PEN_061 : CardDef := { PEN_061_meta with status := .full }

/-- Skywarden gives defense and creates Gold after destroying a Golden Cog. -/
def PEN_165_Y : CardDef := { WTR.draftCard PEN_165_Y_meta [
    .triggered .onDefend false none none {
      body := .prim (.galvanize (.defenseAndGold 1 DYN.DYN_243.id false)) }]
  with status := .full }

/-- Reduce the power of the attack that this card defends. -/
def dragDown (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .grant (.obj .currentAttack) (.addPower (.const (-Int.ofNat amount))) .thisChainLink }]

/-- Drag Down, red. -/
def PEN_331_R : CardDef :=
  { dragDown PEN_331_R_meta 3 with status := .full }

/-- Drag Down, yellow. -/
def PEN_332_Y : CardDef :=
  { dragDown PEN_332_Y_meta 2 with status := .full }

/-- Drag Down, blue. -/
def PEN_333_B : CardDef :=
  { dragDown PEN_333_B_meta 1 with status := .full }

/-- Discard an ally to add power and Go Again to this attack. -/
def manOverboard (base : CardDef) : CardDef :=
  let ally : CardFilter := { subtypes := [.ally] }
  let reward : Effect := .seqL [
    .grant .self_ (.addPower (.const 1)) .thisChainLink,
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink ]
  let pay := Effect.discardChosen .controller ally ally reward .nop
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .ifThen (.zoneCountGe .controller .hand ally 1) (.may pay .nop) .nop }]

/-- Scuttle Toes untaps an allied creature and destroys it at the beginning of the end phase. -/
def PEN_155 : CardDef :=
  { WTR.draftCard PEN_155_meta [.activated .instant false { resources := 2 }
    [{ cost := .destroySelf }] none false {
      targets := [{ kind := .permanent .controller, filter := { subtypes := [.ally] } }]
      body := .prim (.tapCards (.untapThenDestroyAtEnd (.slot 0))) }] with status := .full }

/-- Gloves of Azure Waves gain defense and Blade Break while two blue cards are pitched. -/
def PEN_167 : CardDef :=
  let tide := Condition.zoneCountGe .controller .pitch { color := some .blue } 2
  let base := { PEN_167_meta with front := {
    PEN_167_meta.front with keywords := PEN_167_meta.front.keywords.filter (· != .bladeBreak) } }
  { WTR.draftCard base [
    .static_ (some tide) .self_ (.addDefense (.const 3)),
    .static_ (some tide) .self_ (.grantKeyword .bladeBreak) ] with status := .full }

/-- Trench of Watery Depths offers a pitch from face-up blue cards in its controller's graveyard. -/
def PEN_168 : CardDef :=
  { WTR.draftCard PEN_168_meta [.triggered .onDefend false none none {
    body := .pitchGraveyardCard { color := some .blue } }] with status := .full }

/-- While defending, Beneath the Surface has its own graveyard concealment trigger. -/
def PEN_158_Y : CardDef :=
  { WTR.draftCard PEN_158_Y_meta [.triggered .onDefendingGraveyardEntry false none none {
    body := .prim .concealSourceInGraveyard }] with status := .full }

/-- Man Overboard, red. -/
def PEN_159_R : CardDef := { manOverboard PEN_159_R_meta with status := .full }

/-- Man Overboard, yellow. -/
def PEN_160_Y : CardDef := { manOverboard PEN_160_Y_meta with status := .full }

/-- Man Overboard, blue. -/
def PEN_161_B : CardDef := { manOverboard PEN_161_B_meta with status := .full }

/-- Discard Phoenix Flame to strengthen Draconic attack actions for the rest of this turn. -/
def PEN_254_R : CardDef :=
  let draconic : CardFilter := { CardFilter.attackAction with supertypes := [.talent .draconic] }
  { WTR.draftCard PEN_254_R_meta [] (some {
      extraCosts := [{ cost := .discardChoice { nameIn := ["Phoenix Flame"] } 1 }],
      body := .seqL [
        .grant (.allAttacks draconic) (.addPower (.const 1)) .thisTurn,
        .prim (.draw .controller (.const 2)) ] })
    with status := .full }

/-- Prepare the next attack and optionally convert a named Disease into a resource. -/
def diseaseElixir (base : CardDef) (disease : String) : CardDef :=
  let token : CardFilter := { types := [.token], nameIn := [disease] }
  let resource := Effect.prim (.gainResource .controller (.const 1))
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPower (.const 3)) .thisTurn,
    .destroyPermanentChoice .controller token true resource .nop ] })

/-- High Current Currency exchanges an opponent's permanent's energy counters for Gold tokens. -/
def PEN_323_B : CardDef :=
  { WTR.draftCard PEN_323_B_meta [] (some {
    targets := [{ kind := .opposingPermanent }]
    body := .prim (.clearCountersWithReward (.slot 0) .energy (.tokens DYN.DYN_243.id)) }) with status := .full }

/-- Clearwater Elixir consumes Bloodrot Pox. -/
def PEN_324_R : CardDef := { diseaseElixir PEN_324_R_meta "Bloodrot Pox" with status := .full }

/-- Restvine Elixir consumes Inertia. -/
def PEN_325_R : CardDef := { diseaseElixir PEN_325_R_meta "Inertia" with status := .full }

/-- Sapwood Elixir consumes Frailty. -/
def PEN_326_R : CardDef := { diseaseElixir PEN_326_R_meta "Frailty" with status := .full }

/-- Wax and Wane can strengthen either aura or both, with a search after both modes. -/
def PEN_263_B : CardDef :=
  let blue : TargetSpec := {
    kind := .permanent .controller, filter := { subtypes := [.aura], color := some .blue } }
  let ward : TargetSpec := {
    kind := .permanent .controller, filter := { subtypes := [.aura], requiresWard := true } }
  let counter (index : Nat) := Effect.prim (.addCounter (.slot index) .plusOnePower (.const 1))
  let search := Effect.prim (.searchDeckToTop .controller { nameIn := ["Inner Chi"] })
  { WTR.draftCard PEN_263_B_meta [] (some {
      modes := [
        { targets := [blue], body := counter 0 },
        { targets := [ward], body := counter 0 },
        { targets := [blue, ward], body := .seqL [counter 0, counter 1, search] }] }) with status := .full }

/-- Ransack and Raze targets a landmark of cost X and creates X Gold independently. -/
def PEN_327_B : CardDef :=
  { WTR.draftCard PEN_327_B_meta [] (some {
      targets := [{ kind := .anyPermanent, filter := { subtypes := [.landmark] } }]
      requiresExactXObjectCost := true
      body := .seqL [.prim (.destroy (.slot 0)), .prim (.createTokenAmount .controller DYN.DYN_243.id .xValue)] })
    with status := .full }

/-- Destructive Tendencies removes all counters from the declared item and aura tokens. -/
def PEN_328_B : CardDef :=
  let item : TargetSpec := { kind := .anyPermanent, filter := { types := [.token], subtypes := [.item] } }
  let aura : TargetSpec := { kind := .anyPermanent, filter := { types := [.token], subtypes := [.aura] } }
  let clear (index : Nat) := Effect.prim (.removeAllCounters (.slot index))
  { WTR.draftCard PEN_328_B_meta [] (some {
      modes := [
        { targets := [item], body := clear 0 },
        { targets := [aura], body := clear 0 },
        { targets := [item, aura], body := .seqL [clear 0, clear 1] }] }) with status := .full }

/-- Pilfer the Tomb banishes the selected instant, yellow card, or both in order. -/
def PEN_329_B : CardDef :=
  let instant : TargetSpec := { kind := .cardInZone .opposingHero .graveyard, filter := { types := [.instant] } }
  let yellow : TargetSpec := { kind := .cardInZone .opposingHero .graveyard, filter := { color := some .yellow } }
  let banish (index : Nat) := Effect.prim (.banish (.slot index) false)
  { WTR.draftCard PEN_329_B_meta [] (some {
      modes := [
        { targets := [instant], body := banish 0 },
        { targets := [yellow], body := banish 0 },
        { targets := [instant, yellow], body := .seqL [banish 0, banish 1] }] }) with status := .full }

/-- Shatter Sorcery can destroy a Sigil, shield a hero from arcane damage, or do both. -/
def PEN_330_B : CardDef :=
  let sigil : TargetSpec := { kind := .anyPermanent, filter := { subtypes := [.aura], nameContains := some "Sigil" } }
  let hero : TargetSpec := { kind := .hero }
  let destroySigil := Effect.prim (.destroy (.slot 0))
  let shield (slot : Nat) := Effect.ifThen (.heroInGame (.ownerOfSlot slot))
    (.prim (.preventNextDamage (.ownerOfSlot slot) (.const 1) .thisTurn (some .arcane))) .nop
  { WTR.draftCard PEN_330_B_meta [] (some {
      modes := [
        { targets := [sigil], body := destroySigil },
        { targets := [hero], body := shield 0 },
        { targets := [sigil, hero], body := .seqL [destroySigil, shield 1] }] }) with status := .full }

/-- Make Seismic Surge on entry and boost the next Guardian attack action at the next turn start. -/
def ritesOfEarthlore (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [
    .triggered .onEnterArena false none none { body := .prim (.createToken .controller WTR.WTR_075.id 1) },
    .triggered .onStartOfTurn false none none { body := .seqL [
      .prim (.destroy .self_),
      .grant (.nextCardPlayed WTR.guardianAttackAction) (.addPower (.const power)) .thisTurn ] }]

/-- Rites of Earthlore, red. -/
def PEN_026_R : CardDef := { ritesOfEarthlore PEN_026_R_meta 3 with status := .full }

/-- Rites of Earthlore, yellow. -/
def PEN_027_Y : CardDef := { ritesOfEarthlore PEN_027_Y_meta 2 with status := .full }

/-- Rites of Earthlore, blue. -/
def PEN_028_B : CardDef := { ritesOfEarthlore PEN_028_B_meta 1 with status := .full }

/-- Prevent the next packet of damage of either kind this turn. -/
def cloudCover (base : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.preventNextDamage .controller (.const amount) .thisTurn none) })

/-- Cloud Cover, red. -/
def PEN_246_R : CardDef := { cloudCover PEN_246_R_meta 3 with status := .full }

/-- Cloud Cover, blue. -/
def PEN_248_B : CardDef := { cloudCover PEN_248_B_meta 1 with status := .full }

/-- Prepare the next attack and increase the next ephemeral creation batch. -/
def augmentMist (base : CardDef) (boost : ContinuousMod) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack .any) boost .thisTurn,
    .grant (.player .controller) (.addToNextEphemeralCreation 1) .thisTurn ] })

/-- Billowing Mist gives the next attack power and the next ephemeral creation an extra card. -/
def PEN_272_B : CardDef := { augmentMist PEN_272_B_meta (.addPower (.const 1)) with status := .full }

/-- Spreading Mist gives the next attack go again and the next ephemeral creation an extra card. -/
def PEN_274_B : CardDef := { augmentMist PEN_274_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Overcharge, red. -/
def PEN_243_R : CardDef :=
  { WTR.draftCard PEN_243_R_meta [.static_ (some (.playedInstantCardOnLink false)) .self_ (.addPower (.const 3))] with status := .full }

/-- Overcharge, yellow. -/
def PEN_244_Y : CardDef :=
  { WTR.draftCard PEN_244_Y_meta [.static_ (some (.playedInstantCardOnLink false)) .self_ (.addPower (.const 2))] with status := .full }

/-- Overcharge, blue. -/
def PEN_245_B : CardDef :=
  { WTR.draftCard PEN_245_B_meta [.static_ (some (.playedInstantCardOnLink false)) .self_ (.addPower (.const 1))] with status := .full }

/-- Create a Sigil of Fate only if the resolving spell actually dealt damage. -/
def painfulPremonition (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .livingCard false }]
    body := .seqL [
      .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount)),
      .ifThen .sourceDealtArcaneDamage (.prim (.createToken .controller PEN_120.id 1)) .nop ] })

/-- Painful Premonition, red. -/
def PEN_114_R : CardDef := { painfulPremonition PEN_114_R_meta 3 with status := .full }

/-- Painful Premonition, yellow. -/
def PEN_115_Y : CardDef := { painfulPremonition PEN_115_Y_meta 2 with status := .full }

/-- Painful Premonition, blue. -/
def PEN_116_B : CardDef := { painfulPremonition PEN_116_B_meta 1 with status := .full }

/-- Valahai Riven pays for up to three Seismic Surge tokens when defending. -/
def PEN_022_Y : CardDef :=
  { SUP.resolvingTokenPayment PEN_022_Y_meta .onDefend WTR.WTR_075.id with status := .full }

/-- Count all live defenders with at least six power. -/
def powerOfMakeBelieve (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.addPowerPerDefenderWithPower 6 1)]

/-- Create a Spectral Shield when this attacking or defending card leaves the arena. -/
def shimmeringSpecter (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onLeaveArena false none (some .sourceAttackingOrDefending) {
    body := .prim (.createToken .controller MON.MON_104.id 1) }]

/-- Power of Make Believe, red. -/
def PEN_130_R : CardDef := { powerOfMakeBelieve PEN_130_R_meta with status := .full }

/-- Power of Make Believe, yellow. -/
def PEN_131_Y : CardDef := { powerOfMakeBelieve PEN_131_Y_meta with status := .full }

/-- Power of Make Believe, blue. -/
def PEN_132_B : CardDef := { powerOfMakeBelieve PEN_132_B_meta with status := .full }

/-- Shimmering Specter, red. -/
def PEN_133_R : CardDef := { shimmeringSpecter PEN_133_R_meta with status := .full }

/-- Shimmering Specter, yellow. -/
def PEN_134_Y : CardDef := { shimmeringSpecter PEN_134_Y_meta with status := .full }

/-- Shimmering Specter, blue. -/
def PEN_135_B : CardDef := { shimmeringSpecter PEN_135_B_meta with status := .full }

/-- Grimoire of Fellingsong pays a resource and sacrifices itself for a Runechant. -/
def PEN_092 : CardDef :=
  { WTR.draftCard PEN_092_meta [.activated .instant false { resources := 1 }
    [{ cost := .destroySelf }] none false { body := .prim (.createToken .controller ARC.ARC_112.id 1) }] with status := .full }

/-- Add one resource to card plays for the rest of the turn. -/
def hyperInflation (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .prim (.taxCardPlaysThisTurn 1) }]

/-- Hyper Inflation, red. -/
def PEN_282_R : CardDef := { hyperInflation PEN_282_R_meta with status := .full }

/-- Hyper Inflation, yellow. -/
def PEN_283_Y : CardDef := { hyperInflation PEN_283_Y_meta with status := .full }

/-- Hyper Inflation, blue. -/
def PEN_284_B : CardDef := { hyperInflation PEN_284_B_meta with status := .full }

/-- Ghost Protocol: Architect can be played after Boost and banishes a searched Evo it can afford. -/
def PEN_062_R : CardDef :=
  let maximum := NumExpr.equippedCount .controller TCC.equippedEvo
  let search := Effect.prim (.searchDeck .controller { subtypes := [.evo] } (some 1) .banished false none
    (maxCost := some maximum))
  { WTR.draftCard PEN_062_R_meta [
      .static_ (some .sourceBoostBanishedThisTurn) .self_ .playableFromBanished,
      .triggered .onAttack false none none { body := search } ]
    with status := .full }

/-- Ghost Protocol: Mainframe can be played after its own Boost banishment and counts equipped Evos. -/
def PEN_063_B : CardDef :=
  { WTR.draftCard PEN_063_B_meta [
      .static_ (some .sourceBoostBanishedThisTurn) .self_ .playableFromBanished,
      .static_ none .self_ (.addPower (.equippedCount .controller TCC.equippedEvo)) ]
    with status := .full }

/-- Speed Demon gains power with a live Hyper Driver and creates one when it scrapped a Driver. -/
def PEN_065_R : CardDef :=
  let scrapped := Condition.and_ .scrappedForPlay (.banishedForPlayMatches { nameIn := ["Hyper Driver"] } 1)
  let driver := Effect.prim (.createToken .controller EVO.EVO_234.id 1 [(.steam, 2)])
  { WTR.draftCard PEN_065_R_meta [
      .static_ (some (.and_ .sourceAttacking DYN.controlsHyperDriver)) .self_ (.addPower (.const 1)),
      .triggered .onAttack false none none { body := .ifThen scrapped driver .nop } ]
    with status := .full }

/-- Assembly Module searches for a Hyper Driver and can spend its steam to survive upkeep. -/
def PEN_067_B : CardDef :=
  let destroy := Effect.prim (.destroy .self_)
  let pay := Effect.prim (.removeCounter .self_ .steam (.const 1))
  let card := WTR.draftCard PEN_067_B_meta [
    .triggered .onStartOfTurn false none none {
      body := .ifThen (.sourceCounterLt .steam 1) destroy (.chooseOneL [pay, destroy]) },
    .activated .action false { actionPoints := 1 } [{ cost := .tapSource }] none false {
      body := .prim (.searchDeck .controller { nameIn := ["Hyper Driver"] } (some 1) .arena true none) } ]
  { card with front := { card.front with entryCounters := [(.steam, 1)] }, status := .full }

/-- Heavy Metal Hardcore reads actual Evo cards banished for Boost across the turn. -/
def heavyMetalHardcore (base : CardDef) : CardDef :=
  let evo : CardFilter := { subtypes := [.evo] }
  WTR.draftCard base [.static_ (some (.boostBanishedMatchingThisTurn evo)) .self_ (.addPower (.const 1))]

/-- Heavy Metal Hardcore, red. -/
def PEN_072_R : CardDef := { heavyMetalHardcore PEN_072_R_meta with status := .full }

/-- Heavy Metal Hardcore, yellow. -/
def PEN_073_Y : CardDef := { heavyMetalHardcore PEN_073_Y_meta with status := .full }

/-- Heavy Metal Hardcore, blue. -/
def PEN_074_B : CardDef := { heavyMetalHardcore PEN_074_B_meta with status := .full }

/-- Helm of Unity. -/
def PEN_044 : CardDef :=
  { WTR.unityArmor PEN_044_meta with status := .full }

/-- Plating of Unity. -/
def PEN_045 : CardDef :=
  { WTR.unityArmor PEN_045_meta with status := .full }

/-- Gauntlets of Unity. -/
def PEN_046 : CardDef :=
  { WTR.unityArmor PEN_046_meta with status := .full }

/-- Pillar of Unity. -/
def PEN_047 : CardDef :=
  { WTR.unityArmor PEN_047_meta with status := .full }

/-- Serpent's Kiss creates Ephemeral reactions and can banish a privately viewed card on a hero hit. -/
def PEN_262_B : CardDef :=
  let fang := Effect.prim (.createCard .controller MST.MST_023.id (.const 1) .hand)
  let slither := Effect.prim (.createCard .controller MST.MST_024.id (.const 1) .hand)
  { WTR.draftCard PEN_262_B_meta [
      .triggered .onAttack false none none {
        body := .ifThen .transcendedThisTurn (.seqL [fang, slither]) (.chooseOne (.ofList [fang, slither])) },
      .triggered .onHitHero false none none {
        body := .prim (.lookDeckToBanish .defendingHero 2 .any false) } ] with status := .full }

/-- Basalt Boots gain defense while their controller has a Seismic Surge. -/
def PEN_019 : CardDef :=
  { WTR.draftCard PEN_019_meta [
    WTR.tokenDefense (WTR.controlsNamedToken ["Seismic Surge"]) 1 ] with status := .full }

/-- Feign Vengeance draws if a card still defends it as its link resolves. -/
def PEN_036_B : CardDef :=
  { WTR.draftCard PEN_036_B_meta [.triggered .onChainLinkResolves false none none {
      body := .ifThen .defendedByAnyCard (.prim (.draw .controller (.const 1))) .nop }] with status := .full }

/-- These cards require a previously pitched card with six or more power. -/
def sixPowerPitch : CardFilter := { minPower := some 6 }

/-- The arms have Spellvoid when the controller has pitched a sufficiently powerful card. -/
def PEN_004 : CardDef :=
  let base := { PEN_004_meta with front := {
    PEN_004_meta.front with keywords := PEN_004_meta.front.keywords.filter (· != .spellvoid 3) } }
  { WTR.draftCard base [
    .static_ (some (.pitchedMatchingThisTurn sixPowerPitch)) .self_ (.grantKeyword (.spellvoid 3)) ]
    with status := .full }

/-- Bear Hug can only be announced after its controller has already pitched a qualifying card. -/
def bearHug (base : CardDef) : CardDef :=
  { base with front := { base.front with playRequirement := some (.pitchedMatchingThisTurn sixPowerPitch) } }

/-- Bear Hug, red. -/
def PEN_012_R : CardDef := { bearHug PEN_012_R_meta with status := .full }

/-- Bear Hug, yellow. -/
def PEN_013_Y : CardDef := { bearHug PEN_013_Y_meta with status := .full }

/-- Bear Hug, blue. -/
def PEN_014_B : CardDef := { bearHug PEN_014_B_meta with status := .full }

/-- Shroud of the Fate Watcher creates a Sigil of Fate when it leaves the arena. -/
def PEN_107 : CardDef :=
  { WTR.draftCard PEN_107_meta [.triggered .onLeaveArena false none none { body := .prim (.createToken .controller PEN_120.id 1) }] with status := .full }

/-- Silken Shroud creates Ponder when destroyed. -/
def PEN_123 : CardDef :=
  { WTR.draftCard PEN_123_meta [.triggered .onDestroy false none none { body := .prim (.createToken .controller DYN.DYN_244.id 1) }] with status := .full }

/-- Silken Shawl creates Vigor when destroyed. -/
def PEN_124 : CardDef :=
  { WTR.draftCard PEN_124_meta [.triggered .onDestroy false none none { body := .prim (.createToken .controller TCC.TCC_107.id 1) }] with status := .full }

/-- Silken Symphony creates Might when destroyed. -/
def PEN_125 : CardDef :=
  { WTR.draftCard PEN_125_meta [.triggered .onDestroy false none none { body := .prim (.createToken .controller TCC.TCC_105.id 1) }] with status := .full }

/-- Silken Slippers creates Agility when destroyed. -/
def PEN_126 : CardDef :=
  { WTR.draftCard PEN_126_meta [.triggered .onDestroy false none none { body := .prim (.createToken .controller HVY.HVY_240.id 1) }] with status := .full }

/-- Intimidate the declared hero and reward the controller's next successful attack this turn. -/
def badBreath (base : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [
      .prim (.intimidate (.ownerOfSlot 0)),
      .onAttackHitThisTurn {} (.prim (.createToken .controller TCC.TCC_105.id count)) ] })

/-- Bad Breath, red. -/
def PEN_306_R : CardDef := { badBreath PEN_306_R_meta 3 with status := .full }

/-- Bad Breath, yellow. -/
def PEN_307_Y : CardDef := { badBreath PEN_307_Y_meta 2 with status := .full }

/-- Bad Breath, blue. -/
def PEN_308_B : CardDef := { badBreath PEN_308_B_meta 1 with status := .full }

/-- The targeted weapon gains power, with a discount from power counters on controlled swords. -/
def PEN_048_R : CardDef :=
  let swords : CardFilter := { types := [.weapon], subtypes := [.sword] }
  { WTR.draftCard PEN_048_R_meta [
      .static_ none .self_ (.modifyPlayCostPerCounter swords .plusOnePower (-1)) ] (some {
      targets := [WTR.targetWeaponAttack]
      body := .grant (.obj (.slot 0)) (.addPower (.const 5)) .thisChainLink }) with status := .full }

/-- Lay Down the Challenge checks actual hand sizes after the declared hero is intimidated. -/
def PEN_007_Y : CardDef := { WTR.draftCard PEN_007_Y_meta [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [
      .prim (.intimidate (.ownerOfSlot 0)),
      .ifThen (.handCountLess .controller (.ownerOfSlot 0)) (.prim (.draw .controller (.const 1))) .nop ] })
  with status := .full }

/-- An actual Intimidate of another hero enables this attack's Go Again (CR 8.5.10a). -/
def aggressivePounce (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some .intimidatedOpponentThisTurn) .self_ (.grantKeyword .goAgain)]

/-- Aggressive Pounce, red. -/
def PEN_009_R : CardDef := { aggressivePounce PEN_009_R_meta with status := .full }

/-- Aggressive Pounce, yellow. -/
def PEN_010_Y : CardDef := { aggressivePounce PEN_010_Y_meta with status := .full }

/-- Aggressive Pounce, blue. -/
def PEN_011_B : CardDef := { aggressivePounce PEN_011_B_meta with status := .full }

/-- Mind Meets Might replaces each high-power card actually discarded from the hit hero's hand. -/
def PEN_128_R : CardDef := { WTR.draftCard PEN_128_R_meta [
    .triggered .onHitHero false none none {
      body := .prim (.revealAndDiscardHand .defendingHero { minPower := some 6 } true) } ]
  with status := .full }

/-- Seeds of Strength, red. -/
def PEN_201_R : CardDef := { FabCards.FST.seedsOfStrength PEN_201_R_meta 3 with status := .full }

/-- Create the indicated token if a matching talent actually contributed to this play. -/
def talentPitchReward (talent : Talent) (recipient : PlayerRef) (token : CardId) : Effect :=
  .ifThen (.pitchedForCurrentPlay { supertypes := [.talent talent] })
    (.prim (.createToken recipient token 1)) .nop

/-- Arc Bending strengthens damage dealt by Lightning and Elemental attacks on the chain. -/
def PEN_202_R : CardDef :=
  let talents : CardFilter := { anySupertypes := [.talent .lightning, .talent .elemental] }
  let boosted := Effect.grant (.allMatchingCards talents)
    (.addDamageFromMatching 1 (attacksOnly := true)) .thisCombatChain
  { WTR.draftCard PEN_202_R_meta [
    .triggered .onAttack false none none { body := boosted },
    .static_ (some (.pitchedForCurrentPlay { supertypes := [.talent .lightning] })) .self_ (.grantKeyword .goAgain)
  ] with status := .full }

/-- Verdant Tide creates additional Elemental and Runeblade aura tokens, including its Earth Bond. -/
def PEN_203_R : CardDef :=
  let auras : CardFilter := {
    types := [.token], subtypes := [.aura]
    anySupertypes := [.talent .elemental, .class_ .runeblade] }
  { WTR.draftCard PEN_203_R_meta [] (some {
    body := .seqL [
      .grant (.player .controller) (.addTokenCreationMatching auras 1) .thisTurn,
      talentPitchReward .earth .controller ELE.ELE_109.id ] }) with status := .full }

/-- Voltic Veil prevents four damage and deals arcane damage with a Lightning Bond. -/
def PEN_204_R : CardDef :=
  { WTR.draftCard PEN_204_R_meta [] (some {
    body := .seqL [
      .prim (.preventNextDamage .controller (.const 4) .thisTurn),
      .ifThen (.pitchedForCurrentPlay { supertypes := [.talent .lightning] })
        (.prim (.dealArcaneDamageToOpponents 1)) .nop ] }) with status := .full }

/-- Elemental Strike gains each bonus matched by the same hand card banished to play it. -/
def PEN_205_R : CardDef :=
  let matched (talent : Talent) := Condition.banishedForPlayMatches { supertypes := [.talent talent] }
  { WTR.draftCard PEN_205_R_meta [
    .static_ (some (matched .earth)) .self_ (.addPower (.const 2)),
    .static_ (some (matched .lightning)) .self_ (.grantKeyword .goAgain),
    .static_ (some (matched .ice)) .self_ (.grantKeyword .dominate) ]
    (some { body := .nop, extraCosts := [{ cost := .banishHandCard .any }] }) with status := .full }

/-- Colors of Aria gains three talents whenever it is publicly face up. -/
def PEN_206_R : CardDef :=
  { PEN_206_R_meta with
    front := { PEN_206_R_meta.front with faceUpTalents := [.earth, .ice, .lightning] }
    status := .full }

/-- Frosthaven Sheath gives Frostbite to the attacking hero after a paid Ice pitch. -/
def PEN_207_R : CardDef := { WTR.draftCard PEN_207_R_meta [] (some {
    body := talentPitchReward .ice .attackingHero ELE.ELE_111.id }) with status := .full }

/-- Leaven Sheath produces Embodiment of Earth after a paid Earth pitch. -/
def PEN_208_R : CardDef := { WTR.draftCard PEN_208_R_meta [] (some {
    body := talentPitchReward .earth .controller ELE.ELE_109.id }) with status := .full }

/-- Stormwind Sheath produces Embodiment of Lightning after a paid Lightning pitch. -/
def PEN_209_R : CardDef := { WTR.draftCard PEN_209_R_meta [] (some {
    body := talentPitchReward .lightning .controller ELE.ELE_110.id }) with status := .full }

/-- Laden cards strengthen the next attack and pay out their independent Bond. -/
def laden (base : CardDef) (talent : Talent) (token : CardId) (targetHero : Bool := false) : CardDef :=
  let recipient : PlayerRef := if targetHero then .ownerOfSlot 0 else .controller
  WTR.draftCard base [] (some {
    targets := if targetHero then [{ kind := .hero }] else []
    body := .seqL [
      .grant (.nextAttack .any) (.addPower (.const 3)) .thisTurn,
      talentPitchReward talent recipient token ] })

/-- Laden with Earth. -/
def PEN_210_R : CardDef := { laden PEN_210_R_meta .earth ELE.ELE_109.id with status := .full }
/-- Laden with Frost. -/
def PEN_211_R : CardDef := { laden PEN_211_R_meta .ice ELE.ELE_111.id true with status := .full }
/-- Laden with Lightning. -/
def PEN_212_R : CardDef := { laden PEN_212_R_meta .lightning ELE.ELE_110.id with status := .full }

/-- Robe of Resourcefulness grants the resources when it actually leaves the arena. -/
def PEN_108 : CardDef := { WTR.draftCard PEN_108_meta [
    .triggered .onLeaveArena false none none { body := .prim (.gainResource .controller (.const 2)) } ]
  with status := .full }

/-- Tempest Dancers allow the next non-attack action to use instant timing after departure. -/
def PEN_106 : CardDef :=
  let actions : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { WTR.draftCard PEN_106_meta [.triggered .onLeaveArena false none none {
      body := .grant (.player .controller) (.nextCardAsInstant actions) .thisTurn }] with status := .full }

/-- Teklo Trebuchet boosts the next attack that pays Boost during this chain. -/
def PEN_066_B : CardDef := { WTR.draftCard PEN_066_B_meta [
    .triggered .onAttack false none none {
      body := .grant (.nextAttackWithCost .boost) (.addPower (.const 2)) .thisCombatChain } ]
  with status := .full }

/-- Knife Through reads real dagger hits, including flicked daggers, on the open combat chain. -/
def knifeThrough (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.hitWithWeaponThisChain .dagger)) .self_ (.grantKeyword .goAgain)]

/-- Knife Through, red. -/
def PEN_147_R : CardDef := { knifeThrough PEN_147_R_meta with status := .full }

/-- Knife Through, yellow. -/
def PEN_148_Y : CardDef := { knifeThrough PEN_148_Y_meta with status := .full }

/-- Knife Through, blue. -/
def PEN_149_B : CardDef := { knifeThrough PEN_149_B_meta with status := .full }

/-- Volcanic Vice gains Spellvoid after its controller creates Seismic Surge. -/
def PEN_018 : CardDef :=
  { WTR.draftCard { PEN_018_meta with front := { PEN_018_meta.front with keywords := [] } }
      [.static_ (some (.createdObjectThisTurn WTR.WTR_075.id)) .self_ (.grantKeyword (.spellvoid 3))] with status := .full }

/-- Blackstone Greaves gain defense after their controller deals arcane damage. -/
def PEN_096 : CardDef :=
  { WTR.draftCard PEN_096_meta
      [.static_ (some (.dealtArcaneDamageThisTurn false)) .self_ (.addDefense (.const 1))] with status := .full }

/-- Chorus of Rotwood always makes three Runechants, and adds an Embodiment for Decompose. -/
def PEN_213_R : CardDef :=
  { WTR.draftCard PEN_213_R_meta [] (some { body := .seqL [
      .decompose (.prim (.createToken .controller ELE.ELE_109.id 1)),
      .prim (.createToken .controller ARC.ARC_112.id 3) ] }) with status := .full }

/-- Sowing Thorns gains life before optionally decomposing and searching below the total gained. -/
def PEN_214_R : CardDef :=
  let aura : CardFilter := { subtypes := [.aura], supertypes := [.talent .earth] }
  let search := Effect.prim (.searchDeckToTop .controller aura (some (.lifeGainedThisTurn .controller)) true)
  { WTR.draftCard PEN_214_R_meta [] (some { body := .seqL [
      .prim (.gainLife .controller (.const 1)), .decompose (.may search .nop) ] }) with status := .full }

/-- The base chest has two more defense while its controller controls a Hyper Driver. -/
def PEN_059 : CardDef :=
  { WTR.draftCard PEN_059_meta [
      .static_ (some DYN.controlsHyperDriver) .self_ (.addDefense (.const 2)) ] with status := .full }

/-- Snarky Prick privately looks at the attacked hero's top card and punishes red. -/
def PEN_302_R : CardDef :=
  { WTR.draftCard PEN_302_R_meta [.triggered .onAttackHero false none none {
    body := .seqL [
      .prim (.lookAtDeckTop .defendingHero),
      .destroyDeckTop .defendingHero { color := some .red }
        (.grant .self_ (.addPower (.const 4)) .thisChainLink) (onlyIfMatching := true) ] }]
    with status := .full }

/-- Insult to Injury checks the life totals when the attack is declared against a hero. -/
def insultToInjury (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttackHero false none (some (.compareLifeToDefendingHero .gt)) {
    body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }]

/-- Insult to Injury, red. -/
def PEN_303_R : CardDef := { insultToInjury PEN_303_R_meta with status := .full }

/-- Insult to Injury, yellow. -/
def PEN_304_Y : CardDef := { insultToInjury PEN_304_Y_meta with status := .full }

/-- Insult to Injury, blue. -/
def PEN_305_B : CardDef := { insultToInjury PEN_305_B_meta with status := .full }

/-- Add a counter to the actual sharpened weapon that made the target attack. -/
def displayOfCraftsmanship (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [WTR.targetWeaponAttack]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink,
      .ifThen .attackSourceSharpened (.prim (.addCounterToAttackWeapon .plusOnePower 1)) .nop ] })

/-- A strict last-place life total reduces the play's resource payment by one. -/
def hulkUp (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.compareLifeToOtherHeroes .lt)) .self_ (.modifyCost (-1))]

/-- Display of Craftsmanship, red. -/
def PEN_051_R : CardDef := { displayOfCraftsmanship PEN_051_R_meta 4 with status := .full }

/-- Display of Craftsmanship, yellow. -/
def PEN_052_Y : CardDef := { displayOfCraftsmanship PEN_052_Y_meta 3 with status := .full }

/-- Display of Craftsmanship, blue. -/
def PEN_053_B : CardDef := { displayOfCraftsmanship PEN_053_B_meta 2 with status := .full }

/-- Hulk Up, red. -/
def PEN_291_R : CardDef := { hulkUp PEN_291_R_meta with status := .full }

/-- Hulk Up, yellow. -/
def PEN_292_Y : CardDef := { hulkUp PEN_292_Y_meta with status := .full }

/-- Hulk Up, blue. -/
def PEN_293_B : CardDef := { hulkUp PEN_293_B_meta with status := .full }

/-- Graven armor returns for two Silver and gains a defense counter when equipped elsewhere. -/
def gravenArmor (base : CardDef) : CardDef :=
  WTR.draftCard base [
    DYN.silverRecovery (.prim .equipSelfFromGraveyard),
    .triggered .onEquippedOutsideGraveyard false none none {
      body := .prim (.addCounter .self_ .minusOneDefense (.const 1)) } ]

/-- Graven Cowl. -/
def PEN_137 : CardDef := { gravenArmor PEN_137_meta with status := .full }

/-- Graven Vestment. -/
def PEN_138 : CardDef := { gravenArmor PEN_138_meta with status := .full }

/-- Graven Gloves. -/
def PEN_139 : CardDef := { gravenArmor PEN_139_meta with status := .full }

/-- Graven Walkers. -/
def PEN_140 : CardDef := { gravenArmor PEN_140_meta with status := .full }

/-- Seeker Kunai can return as an Item and can be destroyed to strengthen an Assassin attack. -/
def PEN_142_R : CardDef :=
  { WTR.draftCard PEN_142_R_meta [
    DYN.silverRecovery (.prim (.moveCard .self_ .arena .top false)),
    .activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }] none false {
      targets := [{ kind := .attackAction, filter := { supertypes := [.class_ .assassin] } }]
      body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink } ] with status := .full }

/-- Repeat the first deck-top banish once when the first banished card was red. -/
def excessiveBloodloss (base : CardDef) : CardDef :=
  let red : CardFilter := { color := some .red }
  WTR.draftCard base [
    .triggered (.onCompleteBanishContract (.matching red)) false none none {
      body := .prim (.createToken .controller EVR.EVR_195.id 1) },
    .triggered .onHitHero false none none {
      body := .bindBanishTopCount .defendingHero 1 red ⟨0⟩
        (.prim (.banishTopDeck .defendingHero 1 false)) true } ]

/-- Excessive Bloodloss, red. -/
def PEN_144_R : CardDef := { excessiveBloodloss PEN_144_R_meta with status := .full }

/-- Excessive Bloodloss, yellow. -/
def PEN_145_Y : CardDef := { excessiveBloodloss PEN_145_Y_meta with status := .full }

/-- Excessive Bloodloss, blue. -/
def PEN_146_B : CardDef := { excessiveBloodloss PEN_146_B_meta with status := .full }

/-- Transform a Base and discount later Evo card plays for the same equipment slot. -/
def evoBetaBase (base : CardDef) (slot : EquipSlot) (part : Subtype) : CardDef :=
  let matching : CardFilter := { subtypes := [.evo, part] }
  WTR.draftCard base [.static_ none (.allMatching .controller matching) (.modifyCost (-1))]
    (some { body := .prim (.equipEvo slot) })

/-- Evo Beta Base Head. -/
def PEN_068_B : CardDef := { evoBetaBase PEN_068_B_meta .head .head with status := .full }

/-- Evo Beta Base Chest. -/
def PEN_069_B : CardDef := { evoBetaBase PEN_069_B_meta .chest .chest with status := .full }

/-- Evo Beta Base Arms. -/
def PEN_070_B : CardDef := { evoBetaBase PEN_070_B_meta .arms .arms with status := .full }

/-- Evo Beta Base Legs. -/
def PEN_071_B : CardDef := { evoBetaBase PEN_071_B_meta .legs .legs with status := .full }

/-- A Ranger trap creates its aura for the chosen hero and has a separate defense trigger. -/
def trapWithTargetToken (card : CardDef) (token : CardId) (criterion : DefendCriterion)
    (defending : EffectDef) : CardDef :=
  WTR.draftCard card [.triggered (.onDefendAttack criterion) false none none defending]
    (some { targets := [{ kind := .hero }], body := .prim (.createToken (.ownerOfSlot 0) token 1) })

/-- A concealed chest may reveal its hit trigger and give the shown affliction to every opponent. -/
def concealedHitTrap (base : CardDef) (criterion : DefendCriterion) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered (.onOptionalHitFaceDownEquipped criterion) false none none {
    body := .seqL [.prim (.destroy .self_), .prim (.createTokenForEachHero token false)] }]

/-- Concealed Nerve Gas afflicts every opponent after an attack with Go Again hits its hero. -/
def PEN_079 : CardDef :=
  { concealedHitTrap PEN_079_meta (.attackKeyword .goAgain) OUT.OUT_235.id with status := .full }

/-- Concealed Pathogen watches whether the attacking hero used an attack reaction this link. -/
def PEN_080 : CardDef :=
  { concealedHitTrap PEN_080_meta .attackerUsedReaction OUT.OUT_234.id with status := .full }

/-- Concealed Sedative watches whether a hit came from an attack above its base power. -/
def PEN_081 : CardDef :=
  { concealedHitTrap PEN_081_meta .attackAboveBasePower OUT.OUT_236.id with status := .full }

/-- Seismic Shift taps X controlled Seismic Surges to destroy X declared Aura tokens. -/
def PEN_020_R : CardDef :=
  let seismic : CardFilter := { nameIn := ["Seismic Surge"], types := [.token], subtypes := [.aura] }
  { WTR.draftCard PEN_020_R_meta [] (some {
    extraCosts := [{ cost := .tapVariablePermanents seismic }]
    variablePlayTargets := some .auraTokens
    body := .prim (.destroyCards .controller .declaredAuraTokens)
    }) with status := .full }

/-- Gentle Breeze sets every other controlled attack's base power to one while it attacks. -/
def PEN_034_R : CardDef :=
  { WTR.draftCard PEN_034_R_meta [.static_ none .self_ (.setOtherAttackBasePower 1)] with status := .full }

/-- Declare a color as an additional property of this played card. -/
def becomeTheCup (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some { modes := [
    { label := some "Red", addedPlayColor := some .red },
    { label := some "Yellow", addedPlayColor := some .yellow },
    { label := some "Blue", addedPlayColor := some .blue }] })

/-- Become the Cup, red. -/
def PEN_040_R : CardDef := { becomeTheCup PEN_040_R_meta with status := .full }

/-- Become the Cup, yellow. -/
def PEN_041_Y : CardDef := { becomeTheCup PEN_041_Y_meta with status := .full }

/-- Become the Cup, blue. -/
def PEN_042_B : CardDef := { becomeTheCup PEN_042_B_meta with status := .full }

/-- Tiger Trap prevents power gains on all of the attacker's attacks for the rest of the turn. -/
def PEN_083_R : CardDef :=
  { WTR.draftCard PEN_083_R_meta [
      .triggered (.onDefendAttack (.attackerControlsBoostedAttacks 3)) false none none {
        body := .grant (.player .attackingHero) .cantGainPower .thisTurn } ]
    with status := .full }

/-- Rainbow Goo Trap weakens the exact attack and leaves it without abilities. -/
def PEN_085_R : CardDef :=
  { WTR.draftCard PEN_085_R_meta [
      .triggered (.onDefendAttack (.attackAboveBasePowerWithKeywords [.goAgain, .dominate]))
        false none none {
          body := .seqL [
            .grant (.obj .currentAttack) (.addPower (.const (-2))) .thisChainLink,
            .grant (.obj .currentAttack) .loseAllAbilities .thisCombatChain ] } ]
    with status := .full }

/-- Courageous Crossing creates Courage and can strip a counter when it defends a boosted attack. -/
def PEN_086_B : CardDef :=
  { trapWithTargetToken PEN_086_B_meta DTD.DTD_232.id .attackAboveBasePower {
      targets := [{ kind := .anyPermanent }]
      body := .prim (.removeCounter (.slot 0) .plusOnePower (.const 1)) } with status := .full }

/-- Farflight Longbow loads an arrow and expands its controller's arrow targets in multiplayer. -/
def PEN_078 : CardDef :=
  let arrows : CardFilter := { subtypes := [.arrow] }
  { WTR.draftCard PEN_078_meta [
      .activated .instant false { resources := 1 } [{ cost := .tapSource }] none false {
        body := .prim (.putRequiredHandArsenal .controller arrows) },
      .static_ none (.allAttacks arrows) .attackAnyOpposingHeroOrAlly ]
    with status := .full }

/-- Rune Snare tracks individual Aura plays and creations by the attacking player. -/
def PEN_084_R : CardDef :=
  let aura : CardFilter := { subtypes := [.aura] }
  let arrow : CardFilter := { subtypes := [.arrow] }
  { WTR.draftCard PEN_084_R_meta [
      .triggered (.onDefendAttack (.attackerAuraActivityGe 2)) false none none {
        body := .destroyPermanentChoice .controller aura false .nop .nop (some .attackingHero) }]
      (some { body := .grant (.nextAttack arrow) (.addPower (.const 3)) .thisTurn })
    with status := .full }

/-- Frail Swingline makes the attacker discard when their power is below base. -/
def PEN_087_B : CardDef :=
  { trapWithTargetToken PEN_087_B_meta OUT.OUT_235.id .attackBelowBasePower {
    body := .prim (.discardChoice .attackingHero .any (.const 1)) } with status := .full }

/-- Quickening Sand taps a chosen Hero or Ally when defending an attack with Go Again. -/
def PEN_088_B : CardDef :=
  { trapWithTargetToken PEN_088_B_meta WTR.WTR_225.id (.attackKeyword .goAgain) {
    targets := [{ kind := .livingCard }]
    body := .prim (.tapCards (.selected (.slot 0) true)) } with status := .full }

/-- Spellbane Trap strengthens an arrow when played and creates a Spellbane Aegis when it defends. -/
def spellbaneTrap (card : CardDef) (power : Int) : CardDef :=
  WTR.draftCard card [
    .triggered (.onDefendAttack .attackerDealtArcane) false none none
      { body := .prim (.createToken .controller DYN.DYN_246.id 1) } ]
    (some { body := .grant (.nextAttack { subtypes := [.arrow] }) (.addPower (.const power)) .thisTurn })

/-- Spellbane Trap, red. -/
def PEN_089_R : CardDef := { spellbaneTrap PEN_089_R_meta 3 with status := .full }

/-- Spellbane Trap, yellow. -/
def PEN_090_Y : CardDef := { spellbaneTrap PEN_090_Y_meta 2 with status := .full }

/-- Spellbane Trap, blue. -/
def PEN_091_B : CardDef := { spellbaneTrap PEN_091_B_meta 1 with status := .full }

/-- Embalm recycles a Blood Debt attack and can be played with Go Again from banishment. -/
def PEN_193_Y : CardDef :=
  let attack := { CardFilter.attackAction with keywords := [.bloodDebt] }
  { WTR.draftCard PEN_193_Y_meta [
    .static_ none .self_ .playableFromBanished,
    .static_ (some .playedFromBanished) .self_ (.grantKeyword .goAgain) ]
    (some { body := .prim (.putGraveyardCardOnDeck .controller attack true false) })
    with status := .full }

/-- Embraforged Gauntlet is banished instead of entering its owner's graveyard. -/
def PEN_192 : CardDef := { MON.banishInsteadOfGraveyard PEN_192_meta with status := .full }

/-- Engulfing Shadows goes to banishment whenever it would enter a graveyard. -/
def PEN_194_Y : CardDef := { MON.banishInsteadOfGraveyard PEN_194_Y_meta with status := .full }

/-- A defending Depths of Despair waits until combat closes to banish itself. -/
def depthsOfDespair (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .onCombatClose (.prim (.banish .self_ false)) }]

/-- Depths of Despair, red. -/
def PEN_195_R : CardDef := { depthsOfDespair PEN_195_R_meta with status := .full }

/-- Depths of Despair, yellow. -/
def PEN_196_Y : CardDef := { depthsOfDespair PEN_196_Y_meta with status := .full }

/-- Depths of Despair, blue. -/
def PEN_197_B : CardDef := { depthsOfDespair PEN_197_B_meta with status := .full }

/-- Give Go Again to the next action card of the specified color played this turn. -/
def fastingCarcass (base : CardDef) (color : ColorStrip) : CardDef :=
  let action : CardFilter := { types := [.action], color := some color }
  WTR.draftCard base [] (some { body := .grant (.nextCardPlayed action) (.grantKeyword .goAgain) .thisTurn })

/-- Fasting Carcass, red. -/
def PEN_198_R : CardDef := { fastingCarcass PEN_198_R_meta .red with status := .full }

/-- Fasting Carcass, yellow. -/
def PEN_199_Y : CardDef := { fastingCarcass PEN_199_Y_meta .yellow with status := .full }

/-- Fasting Carcass, blue. -/
def PEN_200_B : CardDef := { fastingCarcass PEN_200_B_meta .blue with status := .full }

/-- Chain of Brutality gets Go Again and a hero-hit trigger while at six or more power. -/
def PEN_297_R : CardDef :=
  { WTR.draftCard PEN_297_R_meta [
      .static_ none .self_ (.goAgainAtPower 6),
      .triggered (.onHitHeroAtPower 6) false none none {
        body := .grant (.nextCardPlayed .attackAction) (.nextPlayedCardBasePower 6) .thisTurn } ]
    with status := .full }

/-- Limbs of Lignum Vitae gains defense with at least four public banished Earth cards. -/
def PEN_216 : CardDef :=
  { WTR.draftCard PEN_216_meta [.static_ (some ROS.fourBanishedEarth) .self_ (.addDefense (.const 1))]
    with status := .full }

/-- Move a revealed yellow card into soul and strengthen the attack when it matches. -/
def soulBondBelief (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .prim (.revealDeckTop (.putMatchInSoul { color := some .yellow } false 1)) }]

/-- Soul Bond Belief, red. -/
def PEN_186_R : CardDef := { soulBondBelief PEN_186_R_meta with status := .full }

/-- Soul Bond Belief, yellow. -/
def PEN_187_Y : CardDef := { soulBondBelief PEN_187_Y_meta with status := .full }

/-- Soul Bond Belief, blue. -/
def PEN_188_B : CardDef := { soulBondBelief PEN_188_B_meta with status := .full }

/-- Leave 'Em Speechless prevents plays of the named card from hand. -/
def PEN_301_B : CardDef :=
  let aura := WTR.draftCard PEN_301_B_meta [
    .triggered .onEnterArena false none none { body := .prim (.restrictNamedCard none .playFromHand) },
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) }]
  { aura with front := { aura.front with instantTiming := some .higherLifeThanEachOpponent }, status := .full }

/-- Become the Bottle gains the names of a public card selected on the combat chain. -/
def becomeTheBottle (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none { body := .prim .gainNamesFromChain }]

/-- Become the Bottle, red. -/
def PEN_037_R : CardDef := { becomeTheBottle PEN_037_R_meta with status := .full }

/-- Become the Bottle, yellow. -/
def PEN_038_Y : CardDef := { becomeTheBottle PEN_038_Y_meta with status := .full }

/-- Become the Bottle, blue. -/
def PEN_039_B : CardDef := { becomeTheBottle PEN_039_B_meta with status := .full }

/-- Roaring Beam creates Courage and returns before charging if the soul is empty. -/
def PEN_178_Y : CardDef :=
  { WTR.draftCard PEN_178_Y_meta [] (some { body := .seqL [
    .prim (.createToken .controller DTD.DTD_232.id 1),
    .ifThen (.zoneEmpty .controller .soul) (.seqL [
      .prim (.moveCard .self_ .hand .top false),
      .prim (.putHandCardIntoSoul false { countsAsCharge := true }) ]) .nop ] }) with status := .full }

/-- Blessing of Bellona creates Courage when a card enters its player's soul. -/
def PEN_181_Y : CardDef :=
  { DTD.soulEntryBlessing PEN_181_Y_meta (.prim (.createToken .controller DTD.DTD_232.id 1))
    with status := .full }

/-- Channel the Skybreaker creates two Might at entry and each of its player's action phase starts. -/
def PEN_217_Y : CardDef :=
  let might : EffectDef := { body := .prim (.createToken .controller TCC.TCC_105.id 2) }
  { WTR.draftCard PEN_217_Y_meta [
    .triggered .onEnterArena false none none might,
    .triggered .onStartOfActionPhase false none none might,
    ELE.channelMaintenance (.talent .earth) ] with status := .full }

/-- Sigil of Voltaris deals one arcane damage to a declared hero at entry and at departure. -/
def PEN_237_B : CardDef :=
  let arcane : EffectDef := {
    targets := [{ kind := .hero }]
    body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) }
  { WTR.draftCard PEN_237_B_meta [
    .triggered .onEnterArena false none none arcane,
    .triggered .onLeaveArena false none none arcane,
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Shimmering Mirage can return from banishment while its defending combat chain remains open. -/
def PEN_129_B : CardDef :=
  { WTR.draftCard PEN_129_B_meta [
    .triggered .onChainLinkResolves false none (some .sourceDefending) {
      body := .prim (.banishCardToPlay .self_ .thisCombatChain) } ] with status := .full }

/-- Cut n' Carve checks the targeted sword's power counters after sharpening. -/
def cutAndCarve (base : CardDef) (minimum : Nat) : CardDef :=
  MPW.sharpenSword base minimum (.grant .nextTargetedWeaponAttack (.grantKeyword .dominate) .thisTurn)

/-- Cut n' Carve, red. -/
def PEN_054_R : CardDef := { cutAndCarve PEN_054_R_meta 1 with status := .full }

/-- Cut n' Carve, yellow. -/
def PEN_055_Y : CardDef := { cutAndCarve PEN_055_Y_meta 2 with status := .full }

/-- Cut n' Carve, blue. -/
def PEN_056_B : CardDef := { cutAndCarve PEN_056_B_meta 3 with status := .full }

/-- Tome of Pandemonium lets its player play the cards it banishes from each hero's deck this turn. -/
def PEN_277_Y : CardDef :=
  { WTR.draftCard PEN_277_Y_meta [] (some {
    body := .prim (.banishTopWithPlayPermission .any .thisTurn .eachTop) }) with status := .full }

/-- Fire that Burns Within rewards actually discarding a Phoenix Flame. -/
def PEN_255_R : CardDef :=
  let flame := UPR.phoenixFlame
  let reward := Effect.seqL [
    .prim (.draw .controller (.const 1)),
    .grant .self_ (.addPower (.const 2)) .thisChainLink ]
  { WTR.draftCard PEN_255_R_meta [.triggered .onAttack false none none {
    body := .ifThen (.zoneCountGe .controller .hand flame 1)
      (.may (.discardChosen .controller flame flame reward .nop) .nop) .nop }]
    with status := .full }

/-- Four Feathers One Crown counts the Bannermen in its controller's graveyard on resolution. -/
def PEN_256_R : CardDef :=
  let bannermen : CardFilter := { nameContains := some "Phoenix Bannerman" }
  { WTR.draftCard PEN_256_R_meta [.triggered .onAttack false none none {
    body := .grant .self_ (.addPower (.zoneCountPlus .controller .graveyard bannermen 0)) .thisChainLink }]
    with status := .full }

/-- Each Phoenix Bannerman searches first, then creates its own token. -/
def phoenixBannerman (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.searchDeck .controller UPR.phoenixFlame (some 1) .hand true none),
    .prim (.createToken .controller token 1) ] })

/-- Phoenix Bannerman: Head. -/
def PEN_257_R : CardDef := { phoenixBannerman PEN_257_R_meta DYN.DYN_244.id with status := .full }

/-- Phoenix Bannerman: Chest. -/
def PEN_258_R : CardDef := { phoenixBannerman PEN_258_R_meta TCC.TCC_107.id with status := .full }

/-- Phoenix Bannerman: Arms. -/
def PEN_259_R : CardDef := { phoenixBannerman PEN_259_R_meta TCC.TCC_105.id with status := .full }

/-- Phoenix Bannerman: Legs. -/
def PEN_260_R : CardDef := { phoenixBannerman PEN_260_R_meta HVY.HVY_240.id with status := .full }

/-- Fluid Motion has Go Again after its controller creates a card. -/
def PEN_269_B : CardDef :=
  { WTR.draftCard PEN_269_B_meta [.static_ (some .createdCardThisTurn) .self_ (.grantKeyword .goAgain)]
    with status := .full }

/-- Manifest Muscle has extra power after its controller creates a card. -/
def PEN_270_B : CardDef :=
  { WTR.draftCard PEN_270_B_meta [.static_ (some .createdCardThisTurn) .self_ (.addPower (.const 1))]
    with status := .full }

/-- Mistborn Protector gains defense after its controller creates a card while it is defending. -/
def PEN_271_B : CardDef :=
  { WTR.draftCard PEN_271_B_meta [
    .static_ (some (.and_ .sourceDefending .createdCardThisTurn)) .self_ (.addDefense (.const 1))]
    with status := .full }

/-- Look Within reveals a Chi search result and places it on top after the shuffle. -/
def PEN_273_B : CardDef :=
  { WTR.draftCard PEN_273_B_meta [] (some {
    body := .prim (.searchDeckToTop .controller { subtypes := [.chi] }) }) with status := .full }

/-- Banish a graveyard Aura to deal one arcane damage to the declared hero. -/
def banishAuraForArcane : EffectDef :=
  let aura : CardFilter := { subtypes := [.aura] }
  { targets := [{ kind := .hero }]
    body := .banishChosen .controller .graveyard true aura
      (.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))) .nop aura }

/-- Sigil of Gravespawning targets a hero each time an aura leaves its controller's graveyard. -/
def PEN_098_B : CardDef := { WTR.draftCard PEN_098_B_meta [
  .triggered .onAuraLeavesGraveyard false none none {
    targets := [{ kind := .hero }], body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) },
  .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ] with status := .full }

/-- Sigil of Silphidae can banish another graveyard Aura on entry or departure. -/
def PEN_099_B : CardDef :=
  let aura : CardFilter := { subtypes := [.aura] }
  let strike : EffectDef := {
    targets := [{ kind := .livingCard false, filter := { types := [.hero] }, minCount := 0 }]
    body := .ifThen (.heroInGame (.ownerOfSlot 0))
      (.banishChosen .controller .graveyard true aura
        (.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))) .nop aura (some .self_)) .nop }
  { WTR.draftCard PEN_099_B_meta [
    .triggered .onEnterArena false none none strike,
    .triggered .onLeaveArena false none (some (.not_ .sourceDefending)) strike,
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ] with status := .full }

/-- Runic Fellingsong makes the choice when its attack trigger resolves. -/
def runicFellingsong (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none banishAuraForArcane]

/-- Runic Fellingsong, red. -/
def PEN_100_R : CardDef := { runicFellingsong PEN_100_R_meta with status := .full }

/-- Runic Fellingsong, yellow. -/
def PEN_101_Y : CardDef := { runicFellingsong PEN_101_Y_meta with status := .full }

/-- Runic Fellingsong, blue. -/
def PEN_102_B : CardDef := { runicFellingsong PEN_102_B_meta with status := .full }

/-- Weeping Battleground, red. -/
def PEN_103_R : CardDef :=
  { WTR.draftCard PEN_103_R_meta [] (some banishAuraForArcane) with status := .full }

/-- Weeping Battleground, yellow. -/
def PEN_104_Y : CardDef :=
  { WTR.draftCard PEN_104_Y_meta [] (some banishAuraForArcane) with status := .full }

/-- Weeping Battleground, blue. -/
def PEN_105_B : CardDef :=
  { WTR.draftCard PEN_105_B_meta [] (some banishAuraForArcane) with status := .full }

/-- Astravolt Elemental can discard an instant to draw and create Embodiment of Lightning. -/
def PEN_241_R : CardDef :=
  let instant : CardFilter := { types := [.instant] }
  let reward := Effect.seqL [
    .prim (.draw .controller (.const 1)),
    .prim (.createToken .controller ELE.ELE_110.id 1) ]
  { WTR.draftCard PEN_241_R_meta [.triggered .onAttack false none none {
    body := .ifThen (.zoneCountGe .controller .hand instant 1)
      (.may (.discardChosen .controller instant instant reward .nop) .nop) .nop }]
    with status := .full }

/-- Tentacular Toll conceals chosen Ally cards simultaneously and creates one Gold for each. -/
def tentacularToll (base : CardDef) (limit : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.concealPublicCards (.choose {
    scope := .graveyard (some .controller), filter := { subtypes := [.ally] },
    limit, optional := true, reward := some (.any, DYN.DYN_243.id) })) })

/-- Tentacular Toll, red. -/
def PEN_162_R : CardDef := { tentacularToll PEN_162_R_meta 3 with status := .full }

/-- Tentacular Toll, yellow. -/
def PEN_163_Y : CardDef := { tentacularToll PEN_163_Y_meta 2 with status := .full }

/-- Tentacular Toll, blue. -/
def PEN_164_B : CardDef := { tentacularToll PEN_164_B_meta 1 with status := .full }

/-- Runebleed Robe gives a point of arcane-only prevention after both sacrifices. -/
def PEN_094 : CardDef :=
  { WTR.draftCard PEN_094_meta [
    .activated .instant false {} [{ cost := .destroySelf }, { cost := .destroyPermanent { runechantObject := true } 1 }]
      none false { body := .prim (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane)) } ]
    with status := .full }

/-- Templar Spellbane's arcane shield is larger after any paid weapon activation this turn. -/
def PEN_043 : CardDef :=
  let shield (amount : Int) := Effect.prim (.preventNextDamage .controller (.const amount) .thisTurn (some .arcane))
  { WTR.draftCard PEN_043_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        body := .ifThen .activatedWeaponThisTurn (shield 2) (shield 1) } ]
    with status := .full }

/-- Shallow Water Shark Harpoon rewards an actual arsenal destruction after activating a Cannon. -/
def PEN_166_Y : CardDef :=
  { WTR.draftCard PEN_166_Y_meta [
      .triggered .onHitHero false none (some .activatedCannonThisTurn) {
        body := .prim (.destroyOneArsenal .defendingHero none (some DYN.DYN_243.id)) } ]
    with status := .full }

/-- Carrion Crown draws after paying both the Ally discard and the destruction. -/
def PEN_152 : CardDef :=
  { WTR.draftCard PEN_152_meta [
    .activated .action false {} [{ cost := .discardChoice { subtypes := [.ally] } 1 }, { cost := .destroySelf }]
      none true { body := .prim (.draw .controller (.const 1)) } ] with status := .full }

/-- Reach Beyond the Grave returns an Ally before the discard instruction. -/
def PEN_154 : CardDef :=
  { WTR.draftCard PEN_154_meta [.activated .action false {} [{ cost := .destroySelf }] none true {
    body := .seqL [
      .prim (.recoverGraveyardCard { subtypes := [.ally] } false none),
      .prim (.discardChoice .controller .any (.const 1)) ] }] with status := .full }

/-- Rippling Wave may return a blue attack action card still defending on any open link. -/
def PEN_265 : CardDef :=
  { WTR.draftCard PEN_265_meta [
    .activated .instant false { chi := 3 } [{ cost := .turnSelfFaceUp }] none false {
      body := .prim (.returnDefendingCardToHand { CardFilter.attackAction with color := some .blue } true) } ]
    with status := .full }

/-- Kimono of Layered Lessons gains a defense counter when its paid ability resolves. -/
def PEN_266 : CardDef :=
  { WTR.draftCard PEN_266_meta [
    .activated .instant false { chi := 3 } [{ cost := .turnSelfFaceUp }] none false {
      body := .prim (.addCounter .self_ .plusOneDefense (.const 1)) },
    .triggered .onStartOfTurn false none none { body := .prim (.destroy .self_) } ] with status := .full }

/-- Recede to Mistform turns the selected Cloaked equipment face down after paying X. -/
def PEN_268_B : CardDef :=
  { WTR.draftCard PEN_268_B_meta [] (some {
    body := .prim (.concealCloakedEquipment .xValue) }) with status := .full }

/-- Wind Cutter searches for a Shuriken item after two hits on the current combat chain. -/
def PEN_029 : CardDef :=
  let shuriken : CardFilter := { subtypes := [.item, .shuriken] }
  { WTR.draftCard PEN_029_meta [
    .activated .attackReaction false { resources := 1 } [{ cost := .tapSource }]
      (some (.chainHitsAtLeast 2)) false {
        body := .prim (.searchDeck .controller shuriken (some 1) .arena false none) } ] with status := .full }

/-- Double Cross Strap trades itself for a resource after two hits on this chain. -/
def PEN_031 : CardDef :=
  { WTR.draftCard PEN_031_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some (.chainHitsAtLeast 2)) false {
      body := .prim (.gainResource .controller (.const 1)) } ] with status := .full }

/-- Two Steps Forward creates Agility after two hits on this chain. -/
def PEN_033 : CardDef :=
  { WTR.draftCard PEN_033_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some (.chainHitsAtLeast 2)) false {
      body := .prim (.createToken .controller HVY.HVY_240.id 1) } ] with status := .full }

/-- Solforge Gauntlet moves into its controller's soul when its defended chain closes. -/
def PEN_179 : CardDef :=
  { WTR.draftCard PEN_179_meta [.triggered .onChainClose false none (some .defendedOnThisChain) {
    body := .prim (.putCardIntoSoul) }] with status := .full }

/-- Voltic Vanguard requires a paid instant card before it can set up its shield. -/
def PEN_240 : CardDef :=
  { WTR.draftCard PEN_240_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some (.playedCardTypeThisTurn .instant)) false {
      body := .prim (.preventNextDamage .controller (.const 2) .thisTurn) } ] with status := .full }

/-- Emboldened by the Crowd costs zero after its player is cheered this turn. -/
def PEN_290_Y : CardDef :=
  { WTR.draftCard PEN_290_Y_meta [
    .static_ (some (.crowdResponseThisTurn .cheer)) .self_ (.modifyCost (-3)) ] with status := .full }

/-- Mournful Casket gains one defense after an Ally enters its controller's graveyard. -/
def PEN_153 : CardDef :=
  { WTR.draftCard PEN_153_meta [
    .static_ (some .allyEnteredGraveyardThisTurn) .self_ (.addDefense (.const 1)) ] with status := .full }

/-- Require a yellow soul entry even if the card that entered has since left. -/
def dutyBoundBlitz (base : CardDef) : CardDef :=
  { base with front := { base.front with playRequirement := some (.colorEnteredSoulThisTurn .yellow) } }

/-- Duty Bound Blitz, red. -/
def PEN_183_R : CardDef := { dutyBoundBlitz PEN_183_R_meta with status := .full }

/-- Duty Bound Blitz, yellow. -/
def PEN_184_Y : CardDef := { dutyBoundBlitz PEN_184_Y_meta with status := .full }

/-- Duty Bound Blitz, blue. -/
def PEN_185_B : CardDef := { dutyBoundBlitz PEN_185_B_meta with status := .full }

/-- Sacrifice Unflinching Foothold to deny Dominate to the declared attack. -/
def PEN_318 : CardDef :=
  { WTR.draftCard PEN_318_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        targets := [{ kind := .attackOnChainOrQueue }]
        body := .grant (.obj (.slot 0)) (.denyAttackKeyword .dominate) .thisCombatChain } ]
    with status := .full }

/-- Shattering Grasp sacrifices itself to destroy a declared frozen Ally. -/
def PEN_228 : CardDef :=
  { WTR.draftCard PEN_228_meta [
    .activated .action false {} [{ cost := .destroySelf }] none true {
      targets := [{ kind := .frozenAlly }]
      body := .prim (.destroyFrozenAlly (.slot 0)) } ] with status := .full }
/-- A hero hit can force a payment to protect a frozen arsenal card or permanent. -/
def conquerIcyTerrain (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onHitHero false none none {
      body := .unlessPayResources .defendingHero 2
        (.prim (.destroyCards .defendingHero .frozenArsenalOrPermanent)) } ]

/-- Conquer the Icy Terrain, red. -/
def PEN_231_R : CardDef := { conquerIcyTerrain PEN_231_R_meta with status := .full }
/-- Conquer the Icy Terrain, yellow. -/
def PEN_232_Y : CardDef := { conquerIcyTerrain PEN_232_Y_meta with status := .full }
/-- Conquer the Icy Terrain, blue. -/
def PEN_233_B : CardDef := { conquerIcyTerrain PEN_233_B_meta with status := .full }

/-- Stadium Security gains Ambush in arsenal after its hero has controlled Toughness. -/
def stadiumSecurity (base : CardDef) : CardDef :=
  let printed := { base with front := { base.front with keywords := base.front.keywords.filter (· != .ambush) } }
  WTR.draftCard printed [
    .static_ (some (.and_ .sourceInArsenal (.controlledTokenThisTurn FabCards.SUP.SUP_241.id)))
      .self_ (.grantKeyword .ambush) ]

/-- Stadium Security, red. -/
def PEN_294_R : CardDef := { stadiumSecurity PEN_294_R_meta with status := .full }
/-- Stadium Security, yellow. -/
def PEN_295_Y : CardDef := { stadiumSecurity PEN_295_Y_meta with status := .full }
/-- Stadium Security, blue. -/
def PEN_296_B : CardDef := { stadiumSecurity PEN_296_B_meta with status := .full }

/-- Put on Ice freezes the declared Allies and draws when played from arsenal. -/
def putOnIce (card : CardDef) : CardDef := WTR.draftCard card [] (some {
  targets := [{ kind := .livingCard, filter := { subtypes := [.ally] }, minCount := 0, maxCount := some 3 }]
  body := .seqL [
    .prim (.freezeChosenCard .controller .declaredAllies false),
    .ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop ] })

/-- Put on Ice, red. -/
def PEN_234_R : CardDef := { putOnIce PEN_234_R_meta with status := .full }
/-- Put on Ice, yellow. -/
def PEN_235_Y : CardDef := { putOnIce PEN_235_Y_meta with status := .full }
/-- Put on Ice, blue. -/
def PEN_236_B : CardDef := { putOnIce PEN_236_B_meta with status := .full }

/-- Ion Charged strengthens Lightning or Elemental attacks with Go Again for the rest of the turn. -/
def PEN_242_Y : CardDef :=
  let elements : CardFilter := { anySupertypes := [.talent .lightning, .talent .elemental] }
  { WTR.draftCard PEN_242_Y_meta [] (some {
      body := .grant (.liveAttacks elements false) (.addPowerWithKeyword .goAgain 1) .thisTurn })
    with status := .full }

/-- Whispering Mist strengthens blue attacks and the remaining attacks with Ephemeral. -/
def PEN_267_B : CardDef :=
  let blue : CardFilter := { color := some .blue }
  let ephemeral : CardFilter := { keywords := [.ephemeral], excludeColors := [.blue] }
  { WTR.draftCard PEN_267_B_meta [] (some { body := .seqL [
      .grant (.liveAttacks blue false) (.addPower (.const 1)) .thisTurn,
      .grant (.liveAttacks ephemeral false) (.addPower (.const 1)) .thisTurn ] })
    with status := .full }

/-- Tough as a Rok's printed base power depends on each surviving hero's life total. -/
def PEN_285_B : CardDef :=
  { WTR.draftCard PEN_285_B_meta [.static_ none .self_ (.definePower (.ifLessLifeThanEachOpponent 6 0))]
    with status := .full }

/-- Energy of the Audience gains power for controlled Suspense Auras while its controller trails every other hero. -/
def PEN_286_Y : CardDef :=
  let suspense : CardFilter := { subtypes := [.aura], keywords := [.suspense] }
  { WTR.draftCard PEN_286_Y_meta [
      .static_ (some .lessLifeThanEachOpponent) .self_ (.addPowerPerControlledPermanent suspense 1) ]
    with status := .full }

/-- Frost Spike creates Frostbite in one exposed armor slot of any hero. -/
def PEN_226_B : CardDef := { WTR.draftCard PEN_226_B_meta [] (some {
  body := .prim (.equipmentOperation (.createFrostbiteAt .chooseAny)) }) with status := .full }

/-- Crown of Frozen Thoughts freezes the attacking hero until their next turn starts. -/
def PEN_227 : CardDef :=
  { WTR.draftCard PEN_227_meta [.triggered .onDefend false none none {
      body := .prim (.freezeHero .attackingHero .heroUntilOwnTurn) }]
    with status := .full }

/-- Channel Iceloch Glaze continually checks each opposing hero's arena before freezing their arsenal. -/
def PEN_229_B : CardDef := { WTR.draftCard PEN_229_B_meta [
  .static_ none .self_ .freezeOpposingArsenals,
  ELE.channelMaintenance (.talent .ice) ] with status := .full }

/-- Channel Galcia's Cradle freezes one declared permanent on entry and at each start of turn. -/
def PEN_230_B : CardDef :=
  let freeze : EffectDef := {
    targets := [{ kind := .anyPermanent }], body := .prim (.freezeObject (.slot 0) true) }
  { WTR.draftCard PEN_230_B_meta [
    .triggered .onEnterArena false none none freeze,
    .triggered .onStartOfTurn false none none freeze,
    ELE.channelMaintenance (.talent .ice) ] with status := .full }

/-- Rockyard Rodeo uses the greatest base power of a controlled weapon. -/
def PEN_322_B : CardDef := { WTR.draftCard PEN_322_B_meta [
  .static_ none .self_ (.definePower .highestControlledWeaponBasePower) ] with status := .full }

/-- Two-Faced has the attacker draw before the defender looks at their hand and chooses a discard. -/
def PEN_299 : CardDef :=
  { WTR.draftCard PEN_299_meta [.triggered .onDefend false none none {
      body := .seqL [.prim (.draw .attackingHero (.const 1)),
        .prim (.inspectAndDiscardFromHand .attackingHero .any)] }]
    with status := .full }

/-- Strike Twice can use instant timing after its controller deals arcane damage to an opposing hero. -/
def PEN_238_R : CardDef :=
  let card := WTR.draftCard PEN_238_R_meta [] (some {
    targets := [{ kind := .livingCard }]
    body := .prim (.dealDamageToLiving .arcane (.slot 0) (.const 3)) })
  { card with status := .full, front := { card.front with instantTiming := some .afterArcaneDamageToOpponent } }

/-- Glyph Power Spell deals extra arcane damage if its controller has a Sigil as it resolves. -/
def PEN_113_R : CardDef :=
  let sigil : CardFilter := { nameContains := some "Sigil" }
  let damage (amount : Int) := Effect.prim (.dealDamageToLiving .arcane (.slot 0) (.const amount))
  { WTR.draftCard PEN_113_R_meta [] (some {
    targets := [{ kind := .livingCard }]
    body := .ifThen (.controlledCardsGe sigil 1) (damage 6) (damage 4) }) with status := .full }

/-- Burnished Bunkerplate offers to defend with an action card from arsenal. -/
def PEN_316 : CardDef :=
  { WTR.defendWithHeldCardEquipment PEN_316_meta .arsenal { types := [.action] } with status := .full }

/-- Unyielding Grip gains defense while its controller's hand is empty. -/
def PEN_317 : CardDef :=
  { WTR.draftCard PEN_317_meta [
    .static_ (some (.handCountEq 0)) .self_ (.addDefense (.const 3)) ] with status := .full }

/-- Glory Plate gains defense for every Toughness token that left the arena on either side this turn. -/
def PEN_287 : CardDef :=
  { WTR.draftCard PEN_287_meta [
    .static_ none .self_ (.addDefense (.departedTokenCountThisTurn "Toughness")) ] with status := .full }

/-- A cheered hero who trails every opponent can spend Comeback Kicks for an action point. -/
def PEN_288 : CardDef :=
  let gain := Effect.prim (.gainAP .controller (.const 1))
  { WTR.draftCard PEN_288_meta [.triggered (.onCrowdResponse .cheer) false none none {
    body := .ifThen (.compareLifeToOtherHeroes .lt) (.may (.destroyThen .self_ gain) .nop) .nop } ]
    with status := .full }

/-- Crown of Everbloom trades an arsenal card for a draw and a Spellbane Aegis. -/
def PEN_215 : CardDef :=
  { WTR.draftCard PEN_215_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .prim (.putSelectedCardOnDeckBottom .controller (.arsenalForDrawAndToken DYN.DYN_246.id)) } ]
    with status := .full }

/-- Rip Off the Top draws before pitching and rewards a successful high-power pitch. -/
def PEN_008_Y : CardDef :=
  { WTR.draftCard PEN_008_Y_meta [] (some { body := .seqL [
    .prim (.draw .controller (.const 1)),
    .ifThen (.zoneCountGe .controller .hand .any 2) (.prim (.shuffleZone .controller .hand)) .nop,
    .pitchTopOfHand .controller WTR.power6Filter
      (.grant (.nextAttack .any) (.addPower (.const 3)) .thisTurn) ] }) with status := .full }

/-- Buzzard Helm gains defense after discarding a high-power card at random. -/
def PEN_002 : CardDef :=
  { WTR.draftCard PEN_002_meta [.triggered .onDefend false none none {
    body := WTR.drawAndCheckRandomDiscard (.grant .self_ (.addDefense (.const 1)) .thisTurn) }]
    with status := .full }

/-- Predatory Plating can be spent while the controller has a card with at least six power. -/
def PEN_003 : CardDef :=
  { WTR.draftCard PEN_003_meta [
      .activated .instant false {} [{ cost := .destroySelf }]
        (some (.controlledCardsGe { minPower := some 6 } 1)) false {
          body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Lighten the Load allows one successful discard or item destruction to grant Go Again. -/
def lightenTheLoad (card : CardDef) : CardDef :=
  let item : CardFilter := { subtypes := [.item] }
  let reward := Effect.grant .self_ (.grantKeyword .goAgain) .thisChainLink
  let discard := Effect.discardChosen .controller .any .any reward .nop
  let destroy := Effect.destroyPermanentChoice .controller item false reward .nop
  let empty := Condition.handCountEq 0
  let body := Effect.ifThen (.hasDestructionChoice item)
    (.ifThen empty (.may destroy .nop) (.chooseOneL [.nop, discard, destroy]))
    (.ifThen empty .nop (.may discard .nop))
  WTR.draftCard card [.triggered .onAttack false none none { body }]

/-- Break Open the Chests! exposes every arsenal and creates Gold if at least one is yellow. -/
def PEN_170_Y : CardDef :=
  { WTR.draftCard PEN_170_Y_meta [] (some {
    body := .prim (.arsenalEffect (.revealAllForColorToken .yellow DYN.DYN_243.id 2)) }) with status := .full }

/-- Lighten the Load, red. -/
def PEN_171_R : CardDef := { lightenTheLoad PEN_171_R_meta with status := .full }

/-- Lighten the Load, yellow. -/
def PEN_172_Y : CardDef := { lightenTheLoad PEN_172_Y_meta with status := .full }

/-- Lighten the Load, blue. -/
def PEN_173_B : CardDef := { lightenTheLoad PEN_173_B_meta with status := .full }

/-- Concoct Disorder gains Go Again only after at least two successful arsenal entries. -/
def concoctDisorder (card : CardDef) : CardDef :=
  WTR.draftCard card [.triggered .onAttack false none none {
    body := .prim (.arsenalEffect (.loadForEachHero (.deckTop (some 2)))) }]

/-- Concoct Disorder, red. -/
def PEN_279_R : CardDef := { concoctDisorder PEN_279_R_meta with status := .full }

/-- Concoct Disorder, yellow. -/
def PEN_280_Y : CardDef := { concoctDisorder PEN_280_Y_meta with status := .full }

/-- Concoct Disorder, blue. -/
def PEN_281_B : CardDef := { concoctDisorder PEN_281_B_meta with status := .full }

/-- By the Book may use instant timing at the lowest life total and prohibits action-phase draws. -/
def PEN_289_B : CardDef :=
  let card := WTR.draftCard PEN_289_B_meta [
    .static_ none .self_ .cantDrawDuringActionPhases,
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]
  { card with front := { card.front with instantTiming := some .lowerLifeThanEachOpponent }, status := .full }

/-- Draw, place one card fifth in the deck, and create Seismic Surges next turn. -/
def distantRumbling (base : CardDef) (surges : Nat) : CardDef :=
  WTR.draftCard base [
    .triggered .onEnterArena false none none {
      body := .seqL [.prim (.draw .controller (.const 1)), .prim (.putHandOnDeck .controller (.index 4))] },
    .triggered .onStartOfTurn false none none {
      body := .seqL [.prim (.destroy .self_), .prim (.createToken .controller WTR.WTR_075.id surges)] } ]

/-- Distant Rumbling, red. -/
def PEN_023_R : CardDef := { distantRumbling PEN_023_R_meta 3 with status := .full }

/-- Distant Rumbling, yellow. -/
def PEN_024_Y : CardDef := { distantRumbling PEN_024_Y_meta 2 with status := .full }

/-- Distant Rumbling, blue. -/
def PEN_025_B : CardDef := { distantRumbling PEN_025_B_meta 1 with status := .full }

/-- Submerge requires a hand card to be placed fifth from the top during payment. -/
def submerge (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some {
    extraCosts := [{ cost := .putHandCardAtDeckIndex 4 }]
    body := .nop })

/-- Submerge, red. -/
def PEN_174_R : CardDef := { submerge PEN_174_R_meta with status := .full }

/-- Submerge, yellow. -/
def PEN_175_Y : CardDef := { submerge PEN_175_Y_meta with status := .full }

/-- Submerge, blue. -/
def PEN_176_B : CardDef := { submerge PEN_176_B_meta with status := .full }

/-- Doomsaying increases its Doom count before the heroes choose auras to destroy. -/
def PEN_097_R : CardDef :=
  let doom := CounterKind.named "doom"
  { WTR.draftCard PEN_097_R_meta [
      .triggered .onStartOfEndPhase false none none {
        body := .seqL [
          .prim (.addCounter .self_ doom (.const 1)),
          .prim (.destroyCards .controller (.eachHeroDestroys { subtypes := [.aura] }
            (.sourceCounterCount doom))) ] } ] with status := .full }

/-- Bolt'n Boots grants Go Again to an arrow attack whose power exceeds its base. -/
def PEN_082 : CardDef :=
  { WTR.draftCard PEN_082_meta [
      .activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }] none false {
        targets := [{ kind := .attackAboveBasePower, filter := { subtypes := [.arrow] } }]
        body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink } ]
    with status := .full }

/-- Shield Beater taps to attack and grants Go Again to Visit Anvilheim cards its controller owns. -/
def PEN_015 : CardDef :=
  { WTR.draftCard PEN_015_meta [
      .activated .action false { actionPoints := 1, resources := 4 } [{ cost := .tapSource }] none false {
        body := .prim .weaponAttack },
      .static_ none (.allOwnedMatchingCards .controller { nameIn := ["Visit Anvilheim"] }) (.grantKeyword .goAgain) ]
    with status := .full }

/-- Savage Claw taps to attack and gains power from a six-power card pitched for that attack. -/
def PEN_001 : CardDef :=
  { WTR.draftCard PEN_001_meta [
      .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .tapSource }] none false {
        body := .prim .weaponAttack },
      .static_ (some (.pitchedForCurrentPlay WTR.power6Filter)) .sourceWeaponAttacks
        (.addPower (.const 1)) ] with status := .full }

/-- Synapse Sparkcap taps and banishes an Evo from hand to create a Ponder. -/
def PEN_057 : CardDef :=
  { WTR.draftCard PEN_057_meta [
      .activated .action false { actionPoints := 1 }
        [{ cost := .tapSource }, { cost := .banishHandCard { subtypes := [.evo] } }] none false {
          body := .prim (.createToken .controller DYN.DYN_244.id 1) } ]
    with status := .full }

/-- Blast Rig has one additional power for each equipped Evo and can pay Boost. -/
def PEN_064_R : CardDef := { TCC.mechanicalStrength PEN_064_R_meta with status := .full }

/-- Descend into Madness banishes before the defending hero draws a replacement. -/
def PEN_278_B : CardDef := { WTR.draftCard PEN_278_B_meta [] (some {
  body := .prim (.randomHandMove .defendingHero 1 .banishAndDraw) }) with status := .full }

/-- The Mask adds Spellvoid equal to the number of open chain links its controller attacked on. -/
def PEN_030 : CardDef := { WTR.draftCard PEN_030_meta [
    .static_ none .self_ (.grantSpellvoid .controlledChainLinks) ] with status := .full }

/-- Gloves of Erasure declare an aura token when they leave the arena. -/
def PEN_109 : CardDef := { WTR.draftCard PEN_109_meta [
    .triggered .onLeaveArena false none none {
      targets := [{ kind := .anyPermanent, filter := { types := [.token], subtypes := [.aura] } }]
      body := .prim (.destroy (.slot 0)) } ] with status := .full }

/-- Boo can tap to attack and only has Spellvoid while untapped. -/
def PEN_156_Y : CardDef :=
  let base := { PEN_156_Y_meta with front := { PEN_156_Y_meta.front with keywords := [.wateryGrave] } }
  { WTR.draftCard base [
      .activated .action false { actionPoints := 1 } [{ cost := .tapSource }] none false {
        body := .prim .allyAttack },
      .static_ none .self_ (.grantSpellvoid (.whileUntapped 2)) ] with status := .full }

/-- Bubba-Lubba can attack or spend an Ally's power counter to destroy an Aura token. -/
def PEN_157_Y : CardDef :=
  let base := { PEN_157_Y_meta with
    front := { PEN_157_Y_meta.front with entryCounters := [(.plusOnePower, 1)] } }
  let ally : CardFilter := { subtypes := [.ally] }
  let auraToken : CardFilter := { types := [.token], subtypes := [.aura] }
  { WTR.draftCard base [
      .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .tapSource }] none false {
        body := .prim .allyAttack },
      .activated .action false { actionPoints := 1 } [{ cost := .removeCountersFrom ally .plusOnePower 1 }]
        none true { body := .prim (.destroyCards .controller (.onePermanent auraToken)) } ]
    with status := .full }

/-- Pound of Flesh makes everyone banish a hand card and lose life if it has less than six power. -/
def PEN_189_B : CardDef :=
  { WTR.draftCard PEN_189_B_meta [] (some { body := .prim (.heroGroup (.banishHandForPower 6)) })
    with status := .full }

/-- Topsy Turvy sends cards placed on top of any deck to its bottom for the turn. -/
def PEN_276 : CardDef :=
  { WTR.draftCard PEN_276_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        body := .grant (.player .controller) .putOnDeckBottomInsteadOfTop .thisTurn } ]
    with status := .full }

/-- Embody Greatness temporarily copies a Classic Constructed Living Legend and keeps base life. -/
def PEN_121_Y : CardDef :=
  -- https://fabtcg.com/living-legend/ lists the available names for games with no configured list.
  let known := [
    "Arakni, Marionette", "Aurora, Shooting Star", "Azalea, Ace in the Hole",
    "Bravo, Star of the Show", "Briar, Warden of Thorns", "Chane, Bound by Shadow",
    "Cindra, Dracai of Retribution", "Dash I/O", "Dash, Inventor Extraordinaire",
    "Dromai, Ash Artist", "Enigma, Ledger of Ancestry", "Fai, Rising Rebellion",
    "Florian, Rotwood Harbinger", "Iyslander, Stormbind", "Kayo, Armed and Dangerous",
    "Kano, Dracai of Aether", "Kassai of the Golden Sand", "Lexi, Livewire",
    "Nuu, Alluring Desire", "Oldhim, Grandfather of Eternity", "Oscilio, Constella Intelligence",
    "Prism, Awakener of Sol", "Prism, Sculptor of Arc Light", "Verdance, Thorn of the Rose",
    "Victor Goldmane, High and Mighty", "Viserai, Rune Blood", "Zen, Tamer of Purpose" ]
  { WTR.draftCard PEN_121_Y_meta [] (some {
      body := .prim (.transform (.becomeLivingLegendHero known)) }) with status := .full }

/-- Monolith of Galcia declares any nonempty subset of its four frozen targets. -/
def PEN_225_B : CardDef :=
  let categories : List (String × CardFilter) := [
    ("Ally", { subtypes := [.ally] }),
    ("Aura", { subtypes := [.aura] }),
    ("Equipment", { types := [.equipment] }),
    ("Item", { subtypes := [.item] }) ]
  let combinations := categories.foldr (fun category remaining =>
    remaining ++ remaining.map (category :: ·)) [[]]
  let modes : List ModeSpec := (combinations.filter (!·.isEmpty)).map fun selected =>
    { label := some ("Destroy frozen " ++ String.intercalate ", " (selected.map Prod.fst))
      targets := selected.map fun (_, filter) => { kind := .frozenPermanent, filter }
      body := .seqL (selected.zipIdx.map fun (_, index) => .prim (.destroy (.slot index))) }
  { WTR.draftCard PEN_225_B_meta [] (some { modes }) with status := .full }

/-- Temporal Wobble targets a cheap non-attack action and gives its controller an action point. -/
def PEN_112_R : CardDef :=
  let sigil : CardFilter := { subtypes := [.aura], nameContains := some "Sigil" }
  { WTR.draftCard PEN_112_R_meta [] (some {
      targets := [{ kind := .stackCardCostBelowControlled sigil,
                    filter := { types := [.action], excludeSubtypes := [.attack] } }]
      body := .seqL [
        .prim (.moveCard (.slot 0) .graveyard .top false),
        .prim (.gainAP (.ownerOfSlot 0) (.const 1)) ] })
    with status := .full }

/-- Helm of Safe Haven reveals a deck card to defend, discarding on an attack action reveal. -/
def PEN_314 : CardDef :=
  { WTR.draftCard PEN_314_meta [
      .triggered .onDefend false none none {
        body := .prim (.revealDeckTop (.defendMatchingAndDiscard .attackAction)) } ] with status := .full }

/-- Myrkhellir Helm gets extra defense from Gold and doubles one Gold token draw. -/
def PEN_315 : CardDef :=
  { WTR.draftCard PEN_315_meta [
    .static_ (some (.controlledGoldGe 1)) .self_ (.addDefense (.const 1)),
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .destroySelf }] none true {
      body := .grant (.player .controller) .replaceNextGoldAbilityDraw .thisTurn } ] with status := .full }
/-- Smoldering Steel augments a Dagger hit or replaces a Frostbite event from the graveyard. -/
def PEN_251_R : CardDef :=
  let attack : ModScope := .obj (.slot 0)
  let hit := Effect.prim (.dealDamage .generic .defendingHero (.const 1))
  { WTR.draftCard PEN_251_R_meta [.static_ none .self_ .replaceFrostbiteCreationByBanishFromGraveyard]
    (some {
      targets := [{ kind := .anyAttack, filter := { subtypes := [.dagger] } }]
      body := .seqL [
        .grant attack (.addPower (.const 1)) .thisChainLink,
        .grant attack (.grantTrigger .onHitHero none hit) .thisChainLink ] }) with status := .full }

/-- Rend Flesh lets every sword hit on a hero spend a power counter for life loss this turn. -/
def PEN_050_B : CardDef :=
  let sword : CardFilter := { types := [.weapon], subtypes := [.sword] }
  let spend := Effect.prim (.removeWeaponCounter .triggerAttackSource .plusOnePower
    (optional := true) (onPayment := some (.defendingHero, .loseLife 2)))
  { WTR.draftCard PEN_050_B_meta [] (some {
      body := .onAttackHitThisTurn { filter := sword, hitsHero := true, once := false } spend })
    with status := .full }

/-- Tigrine Reflex follows Crouching Tiger or can be discarded for a Ninja attack reaction. -/
def PEN_035_R : CardDef :=
  let tiger := DYN.createTiger 1 .hand
  let combo := DYN.tigerCombo PEN_035_R_meta 1 true
  { combo with
    front := { combo.front with abilities := [
      .activated .attackReaction false {} [{ cost := .discardSelf }] none false {
        targets := [{ kind := .anyAttack, filter := { supertypes := [.class_ .ninja] } }]
        invalidActivationTargetEffect := some tiger
        body := .seqL [.grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink, tiger] } ] }
    status := .full }

/-- Magmatic Carapace offers a simultaneous tap and resource payment after its controller plays an Aura. -/
def PEN_017 : CardDef :=
  { WTR.draftCard PEN_017_meta [
      .triggered (.onPlayCard { subtypes := [.aura] }) false none none {
        body := .ifThen .sourceCanTap (.mayPayResources .controller 1 (.seqL [
          .prim (.tapCards (.selected .self_ true)), .prim (.createToken .controller WTR.WTR_075.id 1) ])) .nop } ]
    with status := .full }

/-- Sense Weakness buffs the next Guardian attack and passes its actual hero-hit damage to their Allies. -/
def PEN_021_B : CardDef :=
  let guardAttack : ModScope := .nextAttack { supertypes := [.class_ .guardian] }
  { WTR.draftCard PEN_021_B_meta [] (some { body := .seqL [
      .grant guardAttack (.addPower (.const 1)) .thisTurn,
      .grant guardAttack (.grantKeyword .dominate) .thisTurn,
      .grant guardAttack (.grantTrigger .onHitHero none (.prim (.attackHitReward (.damageAllAllies none)))) .thisTurn ] })
    with status := .full }

/-- mBrio Base Digits taps itself and a controlled Cog to gain defense. -/
def PEN_060 : CardDef :=
  { WTR.draftCard PEN_060_meta [
      .activated .instant false {} [
        { cost := .tapSource }, { cost := .setPermanentTapped { subtypes := [.cog] } true } ]
        none false { body := .grant .self_ (.addDefense (.const 1)) .thisTurn } ]
    with status := .full }

/-- While it is attacking, Shapeless Form gives the exact ephemeral attack action played an additional name. -/
def PEN_264_B : CardDef :=
  let ephemeralAttack := { CardFilter.attackAction with keywords := [.ephemeral] }
  { WTR.draftCard PEN_264_B_meta [
      .triggered (.onPlayCardWhileAttacking ephemeralAttack) false none none {
        body := .prim (.modifyCardsByName (.namePlayedCard none)) } ]
    with status := .full }

/-- Lobotomy can equip an Orbitoclast and silence the hero it hits during their next action phase. -/
def PEN_141_R : CardDef :=
  let orbitoclast : CardFilter := { nameIn := ["Orbitoclast"] }
  let equip := Effect.prim (.retrieveWeapon orbitoclast .inventory (mayDecline := true))
  let silence := Effect.ifThen (.controlledNamedCardsGe "Orbitoclast" 1)
    (.grant (.hero .defendingHero) .loseAllAbilities .nextActionPhase) .nop
  { WTR.draftCard PEN_141_R_meta [
      .triggered .onAttack false none none { body := equip },
      .triggered .onHitHero false none none { body := silence } ] with status := .full }

/-- Deep Recesses can banish itself face down to banish a card from each affected hero's graveyard. -/
def PEN_190_B : CardDef :=
  let body := Effect.may (.prim (.banishFromHeroesWithLifeLoss .graveyard true)) .nop
  { WTR.draftCard PEN_190_B_meta [
      .triggered .onChainClose false none (some .sourceAttackedOnThisChain) { body } ] with status := .full }

/-- Blessing of Themis conceals cards that share a name chosen when it enters. -/
def PEN_182_Y : CardDef :=
  { WTR.draftCard PEN_182_Y_meta [
      .triggered .onEnterArena false none none { body := .prim (.modifyCardsByName .concealInBanishment) },
      .triggered .onChosenNameBanished false none none { body := .nop },
      .triggered .onStartOfTurn false none none { body := .prim (.putCardIntoSoul) }]
    with status := .full }

/-- Enflame uses one Draconic-link count before its own effects can change that count. -/
def PEN_250_R : CardDef :=
  let qualifies (minimum : Nat) := Condition.controlledChainLinksGe (.talent .draconic) minimum
  let goAgain := Effect.grant .self_ (.grantKeyword .goAgain) .thisChainLink
  let draconic := Effect.grant .chainAttacks (.addSupertype (.talent .draconic)) .thisCombatChain
  let strength := Effect.grant .self_ (.addPower (.const 2)) .thisChainLink
  let body := Effect.ifThen (qualifies 4) (.seqL [goAgain, draconic, strength])
    (.ifThen (qualifies 3) (.seqL [goAgain, draconic]) (.ifThen (qualifies 2) goAgain .nop))
  { WTR.draftCard PEN_250_R_meta [.triggered .onAttack false none none { body }] with status := .full }

/-- Dynastic Diadem protects controlled Fealty from opposing destruction effects. -/
def PEN_252 : CardDef :=
  let fealty : CardFilter := { types := [.token], nameIn := ["Fealty"] }
  { WTR.draftCard PEN_252_meta [
    .static_ none .self_ (.protectControlledFromOpposingDestruction fealty),
    .static_ (some (.controlledPermanentCountGe fealty 3)) .self_ (.addDefense (.const 1)) ]
    with status := .full }

/-- Havoc Wrap discounts every hero's card plays while it remains tapped. -/
def PEN_275 : CardDef :=
  { WTR.draftCard PEN_275_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .tapSource }] none true { body := .nop },
    .static_ (some .sourceTapped) (.allMatchingCards .any) (.modifyCost (-1)),
    .static_ none .self_ .skipEndPhaseUntapWhileTapped,
    .triggered .onStartOfTurn false none (some .sourceTapped) { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Discarding Herald of Victoria reduces the power of opposing attack cards on the chain. -/
def PEN_177_Y : CardDef :=
  { WTR.draftCard PEN_177_Y_meta [
    .activated .instant false {} [{ cost := .discardSelf }] none false {
      body := .grant (.player .controller) (.modifyCombatParticipantPower .attackAction (-1)) .thisTurn } ]
    with status := .full }

/-- Maintain Haboob by destroying one controlled Ash for each storm counter. -/
def PEN_249_R : CardDef :=
  let storm : CounterKind := .named "storm"
  let upkeep : Effect := .seqL [
    .prim (.addCounter .self_ storm (.const 1)),
    .prim (.payCounterMaintenance (.destroyControlled storm { subtypes := [.ash] })) ]
  { WTR.draftCard PEN_249_R_meta [
    .triggered .onStartOfTurn false none none { body := upkeep },
    .triggered .onOpponentStartOfTurn false none none { body := upkeep },
    .static_ none .self_ (.modifyCombatParticipantPower .attackAction (-1) (opponentsOnly := false)) ]
    with status := .full }

/-- Pay two Silver to equip Graven Gaslight from its current graveyard instance. -/
def PEN_136 : CardDef :=
  let silver : CardFilter := { nameIn := ["Silver"] }
  { WTR.draftCard PEN_136_meta [
    .activated .instant false {} [{ cost := .destroyPermanent silver 2 }] (some .sourceInGraveyard) false {
      body := .prim (.equipFromGraveyard .self_) } ] with status := .full }

/-- Dyed Silk Sleeves sacrifices an off-link Dagger and strengthens a Ninja attack. -/
def PEN_032 : CardDef :=
  let dagger : CardFilter := { types := [.weapon], subtypes := [.dagger], notOnActiveCombatLink := true }
  let attack := { CardFilter.attackAction with supertypes := [.class_ .ninja] }
  let delay := Effect.prim (.equipmentOperation .destroySourceIfAttackMissed)
  { WTR.draftCard PEN_032_meta [
      .activated .attackReaction false { resources := 1 }
        [{ cost := .tapSource }, { cost := .destroyPermanent dagger 1 }] none false {
        targets := [{ kind := .activeAttackingCard, filter := attack }]
        invalidActivationTargetEffect := some delay
        body := .seqL [.grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink, delay] } ]
    with status := .full }

/-- mBrio Base Vizier spends one steam counter from a Hyper Driver during arcane prevention. -/
def PEN_058 : CardDef :=
  let drivers : CardFilter := { nameIn := ["Hyper Driver"] }
  { WTR.draftCard PEN_058_meta [
      .static_ none .self_ (.preventArcaneWithControlledCounter drivers .steam) ] with status := .full }

/-- Beckoning Haunt returns a costed Aura from the graveyard for twice its base cost plus one. -/
def PEN_095 : CardDef :=
  { WTR.draftCard PEN_095_meta [
      .activated .action false { resources := 1 } [{ cost := .destroySelf }] none false {
        targets := [{ kind := .cardInZone .controller .graveyard, filter := { subtypes := [.aura], minCost := some 0 } }]
        activationResourcesPerTargetCost := 2
        body := .prim (.moveCard (.slot 0) .hand .top false) } ]
    with status := .full }

/-- Touch of Reality gains Ward X for the resource amount chosen before tapping it. -/
def PEN_122 : CardDef :=
  let base := { PEN_122_meta with front := { PEN_122_meta.front with keywords := [] } }
  { WTR.draftCard base [
      .activated .instant false {} [{ cost := .payX }, { cost := .tapSource }] none false {
        body := .prim (.equipmentOperation .wardForDeclaredX) } ]
    with status := .full }

/-- Bone Puppetry may return an Ally to fight until the end phase. -/
def PEN_151 : CardDef :=
  { WTR.draftCard PEN_151_meta [.triggered .onDefend false none none {
    body := .prim (.equipmentOperation .returnAllyUntilEndAndDiscard) }] with status := .full }

/-- Solray Plating can banish a soul card to prevent one damage per event. -/
def PEN_180 : CardDef :=
  { WTR.draftCard PEN_180_meta [
      .static_ none .self_ .preventWithSoulAndDestroyAtEnd ] with status := .full }

/-- Vestige replaces the first opposing life gain each turn with loss and Vigor. -/
def PEN_191 : CardDef :=
  { WTR.draftCard PEN_191_meta [
      .static_ none .self_ (.replaceFirstOpposingLifeGain TCC.TCC_107.id) ] with status := .full }

/-- Stormweaver's Aegis lets its owner discard Instants to create independent two-point shields. -/
def PEN_239 : CardDef :=
  { WTR.draftCard PEN_239_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        body := .grant (.player .controller) (.grantInstantDiscardShield 2) .thisTurn } ] with status := .full }

/-- Smoldering Scales can replace a batch of Frostbite created under its controller. -/
def PEN_253 : CardDef :=
  { WTR.draftCard PEN_253_meta [
      .static_ none .self_ .replaceFrostbiteCreationByDestroyingSelf ] with status := .full }

/-- Line Crossers satisfies conditions that compare its controller's life favorably on a tie. -/
def PEN_300 : CardDef :=
  { WTR.draftCard PEN_300_meta [.static_ none .self_ .equalLifeCountsAsHigher] with status := .full }

/-- Glyph Destruction Nodes selects up to one living target for each controlled Sigil Aura. -/
def PEN_111_Y : CardDef :=
  { WTR.draftCard PEN_111_Y_meta [] (some {
      targets := [{ kind := .livingCard false, filter := { heroOrAlly := true }, minCount := 0, maxCount := none }]
      livingTargetCapByPermanents := some { subtypes := [.aura], nameContains := some "Sigil" }
      body := .prim (.arcaneDamageToMany (.livingObjects 3)) }) with status := .full }

/-- Lunar Mirage separately copies each qualifying defender that was added to its attack. -/
def PEN_127_R : CardDef :=
  let defender := { CardFilter.attackAction with minPower := some 6 }
  { WTR.draftCard PEN_127_R_meta [
      .triggered (.onEachDefendingCard defender) false none none {
        body := .prim (.transform .copyDefendingFace) } ] with status := .full }

/-- Mist Hunter's controller searches the hit Mystic hero's deck and banishes any Inner Chi. -/
def PEN_143_R : CardDef :=
  { WTR.draftCard PEN_143_R_meta [
      .triggered (.onCompleteBanishContract (.matching { color := some .blue })) false none none {
        body := .prim (.createToken .controller EVR.EVR_195.id 1) },
      .triggered .onHitHero false none (some (.activeDefenderSupertype (.talent .mystic))) {
        body := .prim (.searchDeck .defendingHero { nameIn := ["Inner Chi"] } none .banished false none) } ]
    with status := .full }

/-- Walk in My Shoes boosts its above-base attack and halves the hit hero's attack actions. -/
def PEN_298_Y : CardDef :=
  let affected := ModScope.allMatching .defendingHero CardFilter.attackAction
  { WTR.draftCard PEN_298_Y_meta [
      .static_ none .self_ (.addPowerAboveBase 1),
      .triggered .onCrush false none none {
        body := .seqL [
          .grant affected .halveBasePowerRoundedUp .untilEndOfNextTurn,
          .grant affected .halveBaseDefenseRoundedUp .untilEndOfNextTurn ] } ]
    with status := .full }

/-- Cheating Scoundrel loads one attack's power and Gold wager, then offers to reverse a loss. -/
def PEN_169_R : CardDef :=
  let next := ModScope.nextAttack CardFilter.attackAction
  let gold := Effect.prim (.wager .self_ (.tokens [DYN.DYN_243.id]))
  { WTR.draftCard PEN_169_R_meta [] (some {
      body := .seqL [
        .grant next (.addPower (.const 3)) .thisTurn,
        .grant next (.grantTrigger .onAttack none gold) .thisTurn,
        .grant (.player .controller) .replaceNextLostWagerForDiscard .thisTurn ] })
    with status := .full }

/-- Doubling Season increases each independent positive gain while it is face up in any zone. -/
def PEN_218_R : CardDef :=
  { WTR.draftCard PEN_218_R_meta [.static_ none .self_ (.addToEachPowerGain 1)] with status := .full }

/-- Logical cards introduced with Compendium of Rathe. -/
def penCards : List CardDef :=
  let overrides := [
    PEN_177_Y, PEN_249_R, PEN_252, PEN_275, PEN_276,
  PEN_111_Y, PEN_127_R, PEN_143_R, PEN_169_R, PEN_218_R, PEN_298_Y,
  PEN_020_R, PEN_032, PEN_034_R, PEN_040_R, PEN_041_Y, PEN_042_B, PEN_058, PEN_083_R, PEN_085_R, PEN_095, PEN_122, PEN_151, PEN_180, PEN_191, PEN_239, PEN_253, PEN_300,
  PEN_015, PEN_017, PEN_021_B, PEN_060, PEN_078, PEN_079, PEN_080, PEN_081, PEN_084_R, PEN_086_B, PEN_141_R, PEN_182_Y, PEN_190_B, PEN_250_R, PEN_251_R, PEN_264_B,
  PEN_001, PEN_023_R, PEN_024_Y, PEN_025_B, PEN_057, PEN_082, PEN_097_R, PEN_174_R, PEN_175_Y, PEN_176_B, PEN_289_B,
  PEN_002, PEN_003, PEN_008_Y, PEN_030, PEN_035_R, PEN_043, PEN_050_B, PEN_062_R, PEN_063_B, PEN_064_R, PEN_065_R, PEN_067_B, PEN_109, PEN_112_R, PEN_121_Y, PEN_155, PEN_156_Y, PEN_157_Y, PEN_158_Y, PEN_189_B, PEN_225_B, PEN_314, PEN_315, PEN_166_Y, PEN_167, PEN_168, PEN_170_Y, PEN_171_R, PEN_172_Y, PEN_173_B, PEN_278_B,
  PEN_279_R, PEN_280_Y, PEN_281_B,
  PEN_113_R, PEN_215, PEN_287, PEN_288, PEN_316, PEN_317,
  PEN_226_B, PEN_227, PEN_229_B, PEN_230_B, PEN_299,
  PEN_242_Y, PEN_267_B, PEN_285_B, PEN_286_Y,
  PEN_294_R, PEN_295_Y, PEN_296_B,
  PEN_234_R, PEN_235_Y, PEN_236_B,
  PEN_228,
  PEN_231_R, PEN_232_Y, PEN_233_B, PEN_318,
  PEN_153, PEN_183_R, PEN_184_Y, PEN_185_B,
  PEN_290_Y,
  PEN_029, PEN_031, PEN_033, PEN_179, PEN_240,
  PEN_265, PEN_266, PEN_268_B,
  PEN_094, PEN_152, PEN_154,
  PEN_162_R, PEN_163_Y, PEN_164_B,
  PEN_098_B, PEN_099_B, PEN_100_R, PEN_101_Y, PEN_102_B, PEN_103_R, PEN_104_Y, PEN_105_B, PEN_241_R,
  PEN_255_R, PEN_256_R, PEN_257_R, PEN_258_R, PEN_259_R, PEN_260_R,
  PEN_269_B, PEN_270_B, PEN_271_B, PEN_273_B,
  PEN_277_Y,
  PEN_054_R, PEN_055_Y, PEN_056_B,
  PEN_129_B,
  PEN_178_Y, PEN_181_Y, PEN_217_Y, PEN_237_B, PEN_238_R,
  PEN_037_R, PEN_038_Y, PEN_039_B,
  PEN_301_B,
  PEN_186_R, PEN_187_Y, PEN_188_B, PEN_193_Y,
  PEN_087_B, PEN_088_B, PEN_089_R, PEN_090_Y, PEN_091_B, PEN_192, PEN_194_Y, PEN_195_R, PEN_196_Y, PEN_197_B,
  PEN_198_R, PEN_199_Y, PEN_200_B, PEN_216, PEN_297_R,
  PEN_068_B, PEN_069_B, PEN_070_B, PEN_071_B,
  PEN_137, PEN_138, PEN_139, PEN_140, PEN_142_R, PEN_144_R, PEN_145_Y, PEN_146_B,
  PEN_051_R, PEN_052_Y, PEN_053_B, PEN_291_R, PEN_292_Y, PEN_293_B,
  PEN_302_R, PEN_303_R, PEN_304_Y, PEN_305_B,
  PEN_059,
  PEN_018, PEN_096, PEN_213_R, PEN_214_R,
  PEN_066_B, PEN_106,
  PEN_108,
  PEN_147_R, PEN_148_Y, PEN_149_B,
  PEN_201_R, PEN_202_R, PEN_203_R, PEN_204_R, PEN_205_R, PEN_206_R, PEN_207_R, PEN_208_R, PEN_209_R, PEN_210_R, PEN_211_R, PEN_212_R,
  PEN_128_R,
  PEN_007_Y, PEN_009_R, PEN_010_Y, PEN_011_B,
  PEN_048_R,
  PEN_306_R,PEN_307_Y,PEN_308_B,
  PEN_004, PEN_012_R, PEN_013_Y, PEN_014_B, PEN_107, PEN_123, PEN_124, PEN_125, PEN_126,
  PEN_019, PEN_036_B,
  PEN_044, PEN_045, PEN_046, PEN_047,

  PEN_262_B, PEN_263_B,
  PEN_092,
  PEN_022_Y,
    PEN_114_R, PEN_115_Y, PEN_116_B,
  PEN_130_R, PEN_131_Y, PEN_132_B, PEN_133_R, PEN_134_Y, PEN_135_B, PEN_136,
  PEN_282_R, PEN_283_Y, PEN_284_B,
  PEN_072_R, PEN_073_Y, PEN_074_B,
  PEN_243_R, PEN_244_Y, PEN_245_B,
    PEN_026_R, PEN_027_Y, PEN_028_B, PEN_246_R, PEN_248_B,
    PEN_272_B, PEN_274_B,
    PEN_322_B, PEN_323_B, PEN_324_R, PEN_325_R, PEN_326_R, PEN_327_B, PEN_328_B, PEN_329_B, PEN_330_B,
    PEN_254_R, PEN_159_R, PEN_160_Y, PEN_161_B,
    PEN_331_R, PEN_332_Y, PEN_333_B,
    PEN_005, PEN_016, PEN_075_R, PEN_076_Y, PEN_077_B, PEN_093, PEN_110,
    PEN_006_B, PEN_049_Y, PEN_061, PEN_150_B, PEN_165_Y, PEN_219_R, PEN_220_Y, PEN_221_B,
    PEN_222_R, PEN_223_Y, PEN_224_B, PEN_117_R, PEN_118_Y, PEN_119_B, PEN_120]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PEN

end
