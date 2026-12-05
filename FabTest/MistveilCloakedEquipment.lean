module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilCloakedEquipment

open Fab FabCards FabTest.CruSimulationFixtures

private def sample : CardDef :=
  { id := ⟨"Fixture attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], color := some .blue,
      power := some 3, defense := some 3, pitch := some 3, cost := some { actionPoints := 1 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (cards : List CardDef) (energy : Nat := 8) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [sample, MON.MON_104]⟩, active := some payer, turn := 3,
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := energy, actionPoints := 4 }

private def equip (s : GameState) (card : CardDef) (slot : ZoneKind) : Option (GameState × ObjId) := do
  let (s, id) ← placeCard s payer slot card
  return (updateSingleObject s id Object.conceal, id)

private def keikoi (card : CardDef) (slot : ZoneKind) (ownTurn : Bool) : Option Bool := do
  let s := { board [card] with active := some (if ownTurn then payer else opponent) }
  let (s, id) ← equip s card slot
  let shown := updateSingleObject s id (fun obj => { obj with faceDown := false })
  let announcement := act (.activateAbility id 0)
  let (paid, events) ← (step 64 s announcement).toOption
  let finished ← runActions paid passBoth
  let (first, _) := applyDamageWithPrevention finished payer .physical 3
  let (second, _) := applyDamageWithPrevention first payer .physical 3
  return card.front.wfBool && !(legalActions shown).contains announcement &&
    events.contains (.madePublic payer id card.id) && events.contains (.destroyed id) &&
    (paid.locate id).isNone && first.lifeOf payer == 28 && second.lifeOf payer == 25

#guard [(MST.MST_071, .head), (MST.MST_072, .chest), (MST.MST_073, .arms), (MST.MST_074, .legs)].all
  fun (card, slot) => [false, true].all fun own => keikoi card slot own == some true

private def begin (s : GameState) : Option GameState :=
  (advance 64 { s with pending := [.startPhaseWork payer, .priority payer 0] } []).toOption.map Prod.fst

private def shell : Option Bool := do
  let card := MST.MST_067
  let (s, id) ← equip (board [card] 0) card .head
  let (s, pitchId) ← placeInHand s payer sample
  let (s, _) ← placeCard s payer .deck sample
  let unflipped ← begin s
  let waiting ← runActions s [act (.activateAbility id 0)]
  let [layer] := waiting.zone .stack | none
  let concealed := (waiting.obj? layer).any fun object =>
    match object.kind with
    | .layer _ (some lki) _ _ => lki.cardId.isNone
    | _ => false
  let (paid, events) ← (step 64 waiting (act (.pitchCard pitchId))).toOption
  let finished ← runActions paid passBoth
  let start ← begin finished
  let after ← if start.pendingTriggers.isEmpty then some start else resolveSingleTrigger start
  return card.front.wfBool && (unflipped.obj? id).any (·.faceDown) && concealed &&
    (waiting.obj? id).any (·.faceDown) && (paid.obj? id).any (!·.faceDown) &&
    events.contains (.madePublic payer id card.id) &&
    (finished.zone (.player payer .hand)).length == 1 && (after.locate id).isNone

#guard shell == some true

private def reaction (card : CardDef) (slot : ZoneKind) (power : Bool) : Option Bool := do
  let (s, gear) ← equip (board [card]) card slot
  let (s, attacker) ← placeInHand s payer sample
  let attacking ← runActions s (act (.playCard attacker) :: (passBoth ++ passBoth))
  let inReaction ← runActions attacking ([⟨.player opponent, .defendDone⟩] ++ passBoth)
  let link ← inReaction.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let (paid, events) ← (step 64 inReaction (act (.activateAbility gear 0 (some target)))).toOption
  let finished ← runActions paid passBoth
  let live ← finished.combat.bind CombatChain.activeLink?
  return card.front.wfBool && (paid.obj? gear).any (!·.faceDown) &&
    events.contains (.madePublic payer gear card.id) &&
    linkAttackPower finished live == (if power then 4 else 3) &&
    linkHasKeyword finished live .goAgain == !power &&
    !(legalActions finished).contains (act (.activateAbility gear 0 (some target)))

#guard reaction MST.MST_069 .arms true == some true
#guard reaction MST.MST_070 .legs false == some true

private def uphold : Option Bool := do
  let card := MST.MST_030
  let (s, gear) ← equip (board [card]) card .arms
  let s := createTokens s payer MON.MON_104.id 1
  let [aura] := s.zone (.player payer .permanent) | none
  let choosing ← runActions s (act (.activateAbility gear 0) :: passBoth)
  let finished ← runActions choosing [act (.pickMode 0)]
  return card.front.wfBool && (finished.obj? aura).any (·.plusPowerCounters == 1) &&
    (finished.obj? gear).any (!·.faceDown)

#guard uphold == some true

end FabTest.MistveilCloakedEquipment
