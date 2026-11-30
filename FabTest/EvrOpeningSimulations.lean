module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEvr
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEvr

/-! # Everfest pitch, chance, and defense -/

namespace FabTest.EvrOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 4 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def attack (name : String) (brute : Bool) (cost : Nat := 0) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some 2, defense := some 3,
               supertypes := if brute then [.class_ .brute] else [],
               cost := some { resources := cost, actionPoints := 1 } } }

private def observe (state : GameState) (action : Action) : Option (GameState × Nat) := do
  let defending ← runActions state (action :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let finished ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
  return (finished, linkAttackPower defending link)

-- EVR000 places its pitch trigger above the attack paid with that card.
private def grandeur : Option Bool := do
  let surge ← FabCards.throughEvrDB.find? ⟨"WTR_075"⟩
  let gem ← FabCards.throughEvrDB.find? ⟨"EVR_000_B"⟩
  let strike := attack "Test action paid from a gem" false 3
  let (held, attackCard) ← placeInHand ((board [gem, surge, strike]).setPool payer { actionPoints := 1 }) payer strike
  let (ready, resource) ← placeInHand held payer gem
  let paying ← runActions ready [play attackCard]
  let (paid, events) ← (step 64 paying ⟨.player payer, .pitchCard resource⟩).toOption
  let [pitched] ← some (paid.zone (.player payer .pitch)) | none
  let [trigger] ← some paid.pendingTriggers | none
  let [layer] ← some (paid.zone .stack) | none
  let resolved ← runActions paid ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let defending ← runActions resolved (passBoth ++ passBoth)
  return events.contains (.pitched payer pitched 3 0) &&
    (paid.poolOf payer).resources == 0 && (paid.poolOf payer).actionPoints == 0 &&
    (paid.zone (.player payer .permanent)).isEmpty && resolved.zone .stack == [layer] &&
    (resolved.zone (.player payer .permanent)).any
      (fun id => (resolved.cardDefOf? id).any (·.id == surge.id)) &&
    (defending.zone .combatChain).length == 1 && gem.front.defense.isNone

#guard grandeur == some true

-- EVR004 uses the rolled number on the next Brute attack, including a
-- weapon. EVR014–EVR016 award five only at the variant's threshold and
-- require an attack action card.
private def rolledGrant (id : CardId) (floor face : Nat) (rolling : Bool) : Option Bool := do
  let card ← FabCards.throughEvrDB.find? id
  let cost := if rolling then 1 else 0
  let ordinary := attack "Test attack outside Brute class" false
  let brute := attack "Test Brute attack action" true
  let sword : CardDef :=
    { id := ⟨"simulation-roll-grant-brute-weapon"⟩
      front := { name := "Test Brute weapon", types := [.weapon], subtypes := [.oneHanded],
                 supertypes := [.class_ .brute], power := some 2,
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let (armed, blade) ← placeCard (board [card, ordinary, brute, sword]) payer .weapon sword
  let (holding, source) ← placeInHand armed payer card
  let (withOrdinary, outside) ← placeInHand holding payer ordinary
  let (withFirst, first) ← placeInHand withOrdinary payer brute
  let (ready, last) ← placeInHand withFirst payer brute
  let chance ← runActions ready (play source :: passBoth)
  let chooses (n : Nat) : Action := ⟨.chance, .die6Roll n⟩
  let resolved ← runActions chance [chooses face]
  let (bypassed, ordinaryPower) ← observe resolved (play outside)
  let (afterWeapon, weaponPower) ← observe bypassed ⟨.player payer, .attackWeapon blade⟩
  let (firstHit, firstPower) ← observe afterWeapon (play first)
  let (_, lastPower) ← observe firstHit (play last)
  return (step 64 chance (chooses 0)).toOption.isNone && (step 64 chance (chooses 7)).toOption.isNone &&
    (resolved.poolOf payer).resources == 3 - cost && (resolved.poolOf payer).actionPoints == 4 &&
    ordinaryPower == 2 && weaponPower == (if rolling then 2 + face else 2) &&
    firstPower == (if !rolling && face >= floor then 7 else 2) && lastPower == 2

#guard [1, 2, 3, 4, 5, 6].all fun face => rolledGrant ⟨"EVR_004_R"⟩ 1 face true == some true
#guard [(⟨"EVR_014_R"⟩, 4), (⟨"EVR_015_Y"⟩, 5), (⟨"EVR_016_B"⟩, 6)].all fun (id, floor) =>
  [1, 2, 3, 4, 5, 6].all fun face => rolledGrant id floor face false == some true

-- EVR008–EVR013 may discard the newly drawn card. Power six is the threshold.
private def discardAttack (id : CardId) (base : Nat) (goAgain discardDraw : Bool) : Option Bool := do
  let source ← FabCards.throughEvrDB.find? id
  let held := attack "Test attack below discard threshold" true
  let drawn := attack "Test attack at discard threshold" true
  let drawn := { drawn with front := { drawn.front with power := some 6 } }
  let (decked, _) ← placeCard (board [source, held, drawn]) payer .deck drawn
  let (holding, original) ← placeInHand decked payer held
  let (ready, played) ← placeInHand holding payer source
  let triggered ← runActions ready (play played :: passBoth)
  let [trigger] ← some triggered.pendingTriggers | none
  let choosing ← runActions triggered
    ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let fresh ← (choosing.zone (.player payer .hand)).find? fun o => (choosing.cardDefOf? o).any (·.id == drawn.id)
  let order := if discardDraw then [fresh, original] else [original, fresh]
  let reordered ← runActions choosing [⟨.chance, .shuffleOrder order⟩]
  let defending ← runActions reordered passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let finished ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
  let discarded := if discardDraw then drawn.id else held.id
  let bonus := if !goAgain && discardDraw then 2 else 0
  return choosing.pending.head? == some (.chanceShuffle (.player payer .hand)) &&
    (choosing.zone (.player payer .deck)).isEmpty &&
    (reordered.zone (.player payer .graveyard)).any (fun o => (reordered.cardDefOf? o).any (·.id == discarded)) &&
    reordered.zone (.player payer .hand) == [if discardDraw then original else fresh] &&
    linkAttackPower defending link == base + bonus &&
    linkHasKeyword defending link .goAgain == (goAgain && discardDraw) &&
    finished.lifeOf opponent == 30 - Int.ofNat (base + bonus) &&
    (finished.poolOf payer).resources == 1 &&
    (finished.poolOf payer).actionPoints == (if goAgain && discardDraw then 4 else 3)

#guard [(⟨"EVR_008_R"⟩, 6), (⟨"EVR_009_Y"⟩, 5), (⟨"EVR_010_B"⟩, 4)].all fun (id, base) =>
  [true, false].all fun drawn => discardAttack id base false drawn == some true
#guard [(⟨"EVR_011_R"⟩, 6), (⟨"EVR_012_Y"⟩, 5), (⟨"EVR_013_B"⟩, 4)].all fun (id, base) =>
  [true, false].all fun drawn => discardAttack id base true drawn == some true

-- EVR027–EVR029 spend the printed resources and limit defense from hand.
private def dominate (id : CardId) (power : Nat) : Option Bool := do
  let source ← FabCards.throughEvrDB.find? id
  let block := attack "Test defense from hand" false
  let gear : CardDef :=
    { id := ⟨"simulation-dominate-equipment"⟩
      front := { name := "Test equipment still allowed against dominate", types := [.equipment],
                 subtypes := [.chest], defense := some 1 } }
  let start := (board [source, block, gear]).setPool payer { resources := 7, actionPoints := 1 }
  let (equipped, chest) ← placeCard start opponent .chest gear
  let (held, played) ← placeInHand equipped payer source
  let (firstHand, first) ← placeInHand held opponent block
  let (ready, second) ← placeInHand firstHand opponent block
  let defending ← runActions ready (play played :: (passBoth ++ passBoth))
  let blockWith (obj : ObjId) : Action := ⟨.player opponent, .defendCard obj⟩
  let once ← runActions defending [blockWith first]
  let blocked ← runActions once [blockWith chest]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let finished ← runActions blocked (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  return (defending.poolOf payer).totalEnergy == 0 &&
    linkHasKeyword blocked link .dominate && !((legalActions once).contains (blockWith second)) &&
    linkAttackPower blocked link == power && linkTotalDefense blocked link == 4 &&
    finished.lifeOf opponent == 34 - Int.ofNat power

#guard [(⟨"EVR_027_R"⟩, 10), (⟨"EVR_028_Y"⟩, 9), (⟨"EVR_029_B"⟩, 8)].all fun (id, power) =>
  dominate id power == some true

end FabTest.EvrOpeningSimulations
