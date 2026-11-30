module

import FabCards.ThroughDyn
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughDyn
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynFamilySimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (initial.setLife payer 60).setLife opponent 60

private def testAttack (name : String) (power : Int) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 2,
               cost := some { actionPoints := 1, resources := 0 } } }

private def beginAttack (s : GameState) (kind : ActionKind) : Option GameState :=
  runActions s (⟨.player payer, kind⟩ :: (passBoth ++ passBoth))

private def finishLink (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def liveLink (s : GameState) : Option ChainLink :=
  s.combat.bind CombatChain.activeLink?

private def randomCost (cid : CardId) (resourceCost basePower : Nat) (goAgain : Bool) : Option Bool := do
  let card ← FabCards.throughDynDB.find? cid
  let high := testAttack "Discard with six power" 6
  let low := testAttack "Discard with five power" 5
  let start := (board [card, high, low]).setPool payer { actionPoints := 1, resources := resourceCost }
  let (one, highId) ← placeInHand start payer high
  let (two, lowId) ← placeInHand one payer low
  let (holding, attack) ← placeInHand two payer card
  let announced ← runActions holding [⟨.player payer, .playCard attack⟩]
  let observe (first other : ObjId) (discarded : CardId) (qualifies : Bool) : Option Bool := do
    let paid ← runActions announced [⟨.chance, .shuffleOrder [first, other]⟩]
    let [fallen] ← some (paid.zone (.player payer .graveyard)) | none
    let defending ← runActions paid (passBoth ++ passBoth)
    let link ← liveLink defending
    let finished ← finishLink defending
    let power := basePower + if qualifies && !goAgain then 3 else 0
    return (paid.cardDefOf? fallen).any (·.id == discarded) &&
      paid.zone (.player payer .hand) == [other] &&
      (paid.poolOf payer).totalEnergy == 0 && (paid.poolOf payer).actionPoints == 0 &&
      linkAttackPower defending link == power &&
      linkHasKeyword defending link .goAgain == (qualifies && goAgain) &&
      finished.lifeOf opponent == 60 - Int.ofNat power &&
      (finished.poolOf payer).actionPoints == (if qualifies && goAgain then 1 else 0)
  return (← observe highId lowId high.id true) && (← observe lowId highId low.id false)

#guard [(⟨"DYN_016_R"⟩, 5), (⟨"DYN_017_Y"⟩, 4), (⟨"DYN_018_B"⟩, 3)].all fun (id, power) =>
  randomCost id 1 power true == some true

#guard [(⟨"DYN_019_R"⟩, 6), (⟨"DYN_020_Y"⟩, 5), (⟨"DYN_021_B"⟩, 4)].all fun (id, power) =>
  randomCost id 3 power false == some true

private def combo (cid : CardId) (basePower bonus : Nat) (goAgain : Bool) (prior : List Bool) :
    Option Bool := do
  let card ← FabCards.throughDynDB.find? cid
  let cat ← FabCards.throughDynDB.find? ⟨"DYN_065"⟩
  let ordinary := testAttack "Previous non-Tiger attack" 1
  let start := (board [card, cat, ordinary]).setPool payer { actionPoints := 6, resources := 8 }
  let (withCard, id) ← placeInHand start payer card
  let ready ← prior.foldlM (fun state isTiger => do
    let (withPrior, priorId) ← placeInHand state payer (if isTiger then cat else ordinary)
    finishLink (← beginAttack withPrior (.playCard priorId))) withCard
  let defending ← beginAttack ready (.playCard id)
  let link ← liveLink defending
  let finished ← finishLink defending
  let qualifies := prior.getLast?.getD false
  let expectedPower := basePower + if qualifies then bonus else 0
  return (defending.combat.map (·.links.length)) == some (prior.length + 1) &&
    linkAttackPower defending link == expectedPower &&
    linkHasKeyword defending link .goAgain == (qualifies && goAgain) &&
    defending.lifeOf opponent - finished.lifeOf opponent == Int.ofNat expectedPower &&
    (finished.poolOf payer).actionPoints ==
      (defending.poolOf payer).actionPoints + if qualifies && goAgain then 1 else 0

#guard [(⟨"DYN_056_R"⟩, 3), (⟨"DYN_057_Y"⟩, 2), (⟨"DYN_058_B"⟩, 1)].all fun (id, power) =>
  [[], [true], [true, false]].all fun prior => combo id power 1 true prior == some true

#guard [(⟨"DYN_059_R"⟩, 3), (⟨"DYN_060_Y"⟩, 2), (⟨"DYN_061_B"⟩, 1)].all fun (id, power) =>
  [[], [true], [true, false]].all fun prior => combo id power 4 false prior == some true

private def startBlessing (s : GameState) (source : ObjId) : Option GameState := do
  let (other, _) ← (advance 64
    { s with phase := .startPhase, active := some opponent, pending := [.startPhaseWork opponent] } []).toOption
  if !other.pendingTriggers.isEmpty || other.locate source != some (.player payer .permanent) then none else
  let (opening, _) ← (advance 64
    { other with phase := .startPhase, active := some payer, pending := [.startPhaseWork payer] } []).toOption
  let [trigger] ← some opening.pendingTriggers | none
  if trigger.source != source then none else
  runActions opening [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]

private def tokenAura (cid token : CardId) (count : Nat) : Option Bool := do
  let aura ← FabCards.throughDynDB.find? cid
  let created ← FabCards.throughDynDB.find? token
  let start := (board [aura, created]).setPool payer { actionPoints := 1, resources := 8 }
  let (holding, id) ← placeInHand start payer aura
  let installed ← runActions holding (⟨.player payer, .playCard id⟩ :: passBoth)
  let [source] ← some (installed.zone (.player payer .permanent)) | none
  let resolved ← startBlessing installed source
  let remaining := resolved.zone (.player payer .permanent)
  return resolved.locate source == none && remaining.length == count &&
    remaining.all (fun obj => (resolved.obj? obj).any (·.kind == .token token))

#guard [(⟨"DYN_179_R"⟩, 3), (⟨"DYN_180_Y"⟩, 2), (⟨"DYN_181_B"⟩, 1)].all fun (id, count) =>
  tokenAura id ⟨"ARC_112"⟩ count == some true

#guard [(⟨"DYN_218_R"⟩, 3), (⟨"DYN_219_Y"⟩, 2), (⟨"DYN_220_B"⟩, 1)].all fun (id, count) =>
  tokenAura id ⟨"MON_104"⟩ count == some true

private def attackAura (cid : CardId) (bonus : Nat) (weapon : Bool) : Option Bool := do
  let aura ← FabCards.throughDynDB.find? cid
  let missed := testAttack "Non-qualifying attack" (if weapon then 6 else 5)
  let six := testAttack "Six-power attack" 6
  let testWeapon : CardDef :=
    { id := ⟨"fixture-weapon"⟩
      front := { name := "Test weapon attack", types := [.weapon], subtypes := [.oneHanded, .sword],
                 power := some 6, abilities := [.activated .action false { actionPoints := 1 } [] none false
                   { body := .prim .weaponAttack }] } }
  let start := (board [aura, missed, six, testWeapon]).setPool payer { actionPoints := 1, resources := 8 }
  let (equipped, blade) ← placeCard start payer .weapon testWeapon
  let (holding, played) ← placeInHand equipped payer aura
  let installed ← runActions holding (⟨.player payer, .playCard played⟩ :: passBoth)
  let [source] ← some (installed.zone (.player payer .permanent)) | none
  let rewarded ← startBlessing installed source
  let prepared := { (rewarded.setPool payer { actionPoints := 3, resources := 0 }) with
    phase := .actionPhase, pending := [.priority payer 0] }
  let (withMiss, missId) ← placeInHand prepared payer missed
  let (withFirst, first) ← placeInHand withMiss payer six
  let (ready, second) ← placeInHand withFirst payer six
  let miss ← beginAttack ready (.playCard missId)
  let missLink ← liveLink miss
  let armed ← finishLink miss
  let firstKind := if weapon then ActionKind.attackWeapon blade else .playCard first
  let secondKind := if weapon then ActionKind.attackWeapon blade else .playCard second
  let benefited ← beginAttack armed firstKind
  let firstLink ← liveLink benefited
  let spent ← finishLink benefited
  let next ← beginAttack spent secondKind
  let lastLink ← liveLink next
  return rewarded.locate source == none && armed.activeEffects.length == 1 &&
    benefited.activeEffects.isEmpty &&
    linkAttackPower miss missLink == (if weapon then 6 else 5) &&
    linkAttackPower benefited firstLink == 6 + bonus &&
    linkAttackPower next lastLink == 6

#guard [(⟨"DYN_013_R"⟩, 3), (⟨"DYN_014_Y"⟩, 2), (⟨"DYN_015_B"⟩, 1)].all fun (id, bonus) =>
  attackAura id bonus false == some true

#guard [(⟨"DYN_073_R"⟩, 3), (⟨"DYN_074_Y"⟩, 2), (⟨"DYN_075_B"⟩, 1)].all fun (id, bonus) =>
  attackAura id bonus true == some true

private def spendGold : Option Bool := do
  let token ← FabCards.throughDynDB.find? ⟨"DYN_243"⟩
  let top := testAttack "Card drawn with Gold" 1
  let start := (board [token, top]).setPool payer { actionPoints := 1, resources := 2 }
  let (ready, _) ← placeCard (createTokens start payer token.id 1) payer .deck top
  let [source] ← some (ready.zone (.player payer .permanent)) | none
  let activation : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let paid ← runActions ready [activation]
  let drew ← runActions paid passBoth
  return paid.locate source == none && paid.zone (.player payer .hand) == [] &&
    (paid.poolOf payer).totalEnergy == 0 && (paid.poolOf payer).actionPoints == 0 &&
    drew.zone (.player payer .deck) == [] && (drew.zone (.player payer .hand)).length == 1 &&
    (drew.poolOf payer).actionPoints == 1 && !(legalActions drew).contains activation

#guard spendGold == some true

private def spendAegis (accept : Bool) : Option Bool := do
  let token ← FabCards.throughDynDB.find? ⟨"DYN_246"⟩
  let start := createTokens (board [token]) payer token.id 1
  let [source] ← some (start.zone (.player payer .permanent)) | none
  let physical := (applyDamageWithPrevention start payer .physical 1).1
  let body := Effect.prim (.dealDamage .arcane (.seated payer) (.const 2))
  let (offered, _) ← (advance 64 { start with pending := [.run opponent ⟨0⟩ false [] [body]] } []).toOption
  let (.chooseReplacement who _ [choice] true :: _) ← some offered.pending | none
  let resolved ← runActions offered [⟨.player payer, .pickReplacement (if accept then some choice else none)⟩]
  return who == payer && physical.lifeOf payer == 59 && (physical.locate source).isSome &&
    (resolved.locate source).isNone == accept && resolved.lifeOf payer == (if accept then 59 else 58)

#guard [true, false].all fun accept => spendAegis accept == some true

end FabTest.DynFamilySimulations
