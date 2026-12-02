module

import FabCards.FST
import FabTest.CruSimulationFixtures
meta import FabCards.FST
meta import FabTest.CruSimulationFixtures

namespace FabTest.FirstStrikeLightningSimulations

open Fab FabCards FabCards.FST FabTest.CruSimulationFixtures

private def lightning : CardDef :=
  { id := ⟨"fixture-first-strike-lightning"⟩
    front := { name := "Fixture Lightning", types := [.instant], supertypes := [.talent .lightning] } }

private def earth : CardDef :=
  { id := ⟨"fixture-first-strike-earth"⟩
    front := { name := "Fixture Earth", types := [.action], supertypes := [.talent .earth] } }

private def block : CardDef :=
  { id := ⟨"fixture-first-strike-block"⟩
    front := { name := "Fixture block", types := [.action], defense := some 2 } }

private def mace : CardDef :=
  WTR.draftCard
    { id := ⟨"fixture-first-strike-mace"⟩
      front := { name := "Fixture mace", types := [.weapon], subtypes := [.club], power := some 3 } }
    [WTR.weaponAttackAbility 0]

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨lightning :: earth :: block :: mace :: cards⟩, active := some payer
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defendDone : Action := ⟨.player opponent, .defendDone⟩

private def instant (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth)

private def combat (s : GameState) (kind : ActionKind) : Option GameState :=
  runActions s (act kind :: (passBoth ++ passBoth))

private def stackTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s [act (.pickTriggerStart payer), ⟨.player trigger.controller, .pickTrigger trigger.id⟩]

private def crackling (card : CardDef) (base : Nat) : Option Bool := do
  let (s, casting) ← placeInHand (board [card]) payer card
  let (s, response) ← placeInHand s payer lightning
  let attacking ← runActions s (act (.playCard casting) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let boosted ← instant attacking response
  let reacting ← runActions boosted (passBoth ++ [defendDone])
  let struck ← runActions reacting (passBoth ++ passBoth)
  return linkAttackPower attacking link == base && linkAttackPower boosted link == base + 1 &&
    struck.lifeOf opponent == 30 - Int.ofNat (base + 1)

#guard [(AUR_007_R, 3), (AUR_015_Y, 2)].all fun (card, base) => crackling card base == some true

private def photon (card : CardDef) (boost : Bool) : Option Bool := do
  let (s, casting) ← placeInHand (board [card]) payer card
  let (s, response) ← placeInHand s payer lightning
  let defending ← combat s (.playCard casting)
  let resolving ← runActions defending (defendDone :: passBoth ++ passBoth)
  let link ← resolving.combat.bind CombatChain.activeLink?
  let ready ← if boost then instant resolving response else some resolving
  let pastLink ← runActions ready passBoth
  return !linkHasKeyword resolving link .goAgain && linkHasKeyword ready link .goAgain == boost &&
    (pastLink.poolOf payer).actionPoints == (if boost then 3 else 2)

#guard [AUR_011_R, AUR_024_B].all fun card =>
  photon card false == some true && photon card true == some true

private def shock (card : CardDef) (boost : Bool) : Option Bool := do
  let (s, casting) ← placeInHand (board [card]) payer card
  let (s, response) ← placeInHand s payer lightning
  let defending ← combat s (.playCard casting)
  let afterHit ← runActions defending (defendDone :: passBoth ++ passBoth)
  let stacked ← stackTrigger afterHit
  let ready ← if boost then instant stacked response else some stacked
  let resolved ← runActions ready passBoth
  return resolved.lifeOf opponent == afterHit.lifeOf opponent - (if boost then 1 else 0)

#guard [AUR_012_R, AUR_019_Y].all fun card =>
  shock card false == some true && shock card true == some true

private def harness (card : CardDef) (amount : Int) (boost : Bool) : Option Bool := do
  let (s, casting) ← placeInHand (board [card]) payer card
  let (s, response) ← placeInHand s payer lightning
  let declaring ← runActions s [act (.playCard casting)]
  let selected ← runActions declaring [act (.pickHeroTarget opponent)]
  let ready ← if boost then instant selected response else some selected
  let resolved ← runActions ready passBoth
  return (legalActions declaring).contains (act (.pickHeroTarget payer)) &&
    resolved.lifeOf opponent == 30 - (if boost then amount else 0)

#guard [(AUR_013_R, 3), (AUR_020_Y, 2)].all fun (card, amount) =>
  harness card amount false == some true && harness card amount true == some true

private def spark (card : CardDef) (accept : Bool) : Option Bool := do
  let (s, casting) ← placeInHand (board [card]) payer card
  let (s, blocker) ← placeInHand s opponent block
  let defending ← combat s (.playCard casting)
  let declared ← runActions defending [⟨.player opponent, .defendCard blocker⟩, defendDone]
  let stacked ← stackTrigger declared
  let offer ← runActions stacked passBoth
  let rewarded ← runActions offer [act (.pickMay accept)]
  let link ← rewarded.combat.bind CombatChain.activeLink?
  return linkAttackPower rewarded link == (card.front.power.getD 0).toNat + (if accept then 1 else 0) &&
    (rewarded.poolOf payer).resources == (if accept then 1 else 2)

#guard [AUR_022_Y, AUR_025_B].all fun card =>
  spark card false == some true && spark card true == some true

private def crackers (weapon accept : Bool) : Option Bool := do
  let card := AUR_005
  let strike := AUR_007_R
  let (s, source) ← placeCard (board [card, strike]) payer .arms card
  let (s, weaponId) ← placeCard s payer .weapon mace
  let (s, cardId) ← placeInHand s payer strike
  let defending ← combat s (if weapon then .attackWeapon weaponId else .playCard cardId)
  let afterHit ← runActions defending (defendDone :: passBoth ++ passBoth)
  let stacked ← stackTrigger afterHit
  let offer ← runActions stacked passBoth
  let resolved ← runActions offer [act (.pickMay accept)]
  return (resolved.locate source).isNone == accept &&
    resolved.lifeOf opponent == afterHit.lifeOf opponent - (if accept then 1 else 0)

#guard [false, true].all fun weapon => [false, true].all fun accept => crackers weapon accept == some true

private def knuckle (accept : Bool) : Option Bool := do
  let card := TER_006
  let strike := AUR_007_R
  let (s, source) ← placeCard (board [card, strike]) payer .arms card
  let (s, casting) ← placeInHand s payer strike
  let declared ← runActions s [act (.playCard casting)]
  let stacked ← stackTrigger declared
  let offer ← runActions stacked passBoth
  let chosen ← runActions offer [act (.pickMay accept)]
  let attacking ← runActions chosen passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (declared.combat.isNone && (chosen.locate source).isNone == accept) &&
    linkAttackPower attacking link == (if accept then 4 else 3)

#guard knuckle false == some true
#guard knuckle true == some true

private def terra (turnPlayer : PlayerId) (accept : Bool) : Option Bool := do
  let card := TER_001
  let token := TCC.TCC_105
  let (s, _) ← placeCard (board [card, token]) payer .hero card
  let (s, _) ← placeCard s opponent .pitch earth
  let bare ← (advance 64 (beginEndPhase { s with active := some turnPlayer } turnPlayer []) []).toOption
  let (s, _) ← placeCard s payer .pitch earth
  let (started, _) ← (advance 64 (beginEndPhase { s with active := some turnPlayer } turnPlayer []) []).toOption
  let [trigger] := started.pendingTriggers | none
  let offer ← runActions started [⟨.player turnPlayer, .pickTriggerStart payer⟩, act (.pickTrigger trigger.id)]
  let done ← runActions offer [act (.pickMay accept)]
  return bare.1.pendingTriggers.isEmpty && controlledPermanentCount done payer token.id == (if accept then 1 else 0) &&
    (done.poolOf payer).resources == (if accept then 1 else 2)

#guard [payer, opponent].all fun turnPlayer => [false, true].all fun accept => terra turnPlayer accept == some true

end FabTest.FirstStrikeLightningSimulations
