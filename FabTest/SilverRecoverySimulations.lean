module

import FabCards.DYN
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SilverRecoverySimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def silver := EVR.EVR_195
private def red := WTR.WTR_203_R
private def blue := WTR.WTR_220_B

private def assassin : CardDef :=
  { id := ⟨"fixture-silver-assassin"⟩
    front := {
      name := "Fixture Assassin attack", supertypes := [.class_ .assassin],
      types := [.action], subtypes := [.attack], power := some 3, cost := some { actionPoints := 1 } } }

private def fixture (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[silver, red, blue, assassin] ++ cards⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def controlledSilver (state : GameState) : Nat :=
  (state.zone (.player payer .permanent)).countP fun id => (state.cardDefOf? id).any (·.id == silver.id)

private def recovers (card : CardDef) (zone : ZoneKind) (count : Nat) (accept : Bool) : Option Bool := do
  let (s, buried) ← placeCard (fixture [card]) payer .graveyard card
  let tokens := createTokens s payer silver.id count
  let starting := { tokens with phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (queued, _) ← (advance 64 starting []).toOption
  let [trigger] := queued.pendingTriggers | none
  let ready ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let finished ← if count >= 2 then runActions ready [act (.pickMode (if accept then 1 else 0))] else some ready
  let restored := accept && count >= 2
  return (finished.locate buried).isNone == restored &&
    controlledSilver finished == (if restored then count - 2 else count) &&
    ((finished.zone (.player payer zone)).filter fun id =>
      (finished.cardDefOf? id).any (·.id == card.id)).length == (if restored then 1 else 0) &&
    (finished.zone (.player payer zone)).all (fun id => (finished.obj? id).any (·.minusDefenseCounters == 0))

#guard [
  (DYN.DYN_117, ZoneKind.legs), (DYN.DYN_118, .head), (PEN.PEN_137, .head), (PEN.PEN_138, .chest),
  (PEN.PEN_139, .arms), (PEN.PEN_140, .legs), (PEN.PEN_142_R, .permanent)
].all fun (card, zone) => [1, 2, 3].all fun count => [false, true].all fun accept =>
  recovers card zone count accept == some true

private def startsWorn (card : CardDef) (zone : ZoneKind) : Option Bool := do
  let (s, initial) ← placeCard (fixture [card]) payer zone card
  let (resolved, _) ← (advance 64 { s with pending := [.openingDraws] } []).toOption
  return (resolved.obj? initial).any (·.minusDefenseCounters == 1)

#guard [(PEN.PEN_137, ZoneKind.head), (PEN.PEN_138, .chest), (PEN.PEN_139, .arms), (PEN.PEN_140, .legs)].all
  fun (card, zone) => startsWorn card zone == some true

private def attacking (state : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand state payer card
  runActions s (act (.playCard id) :: passBoth ++ passBoth)

private def reaction (item : CardDef) (zone : ZoneKind) : Option Bool := do
  let (s, source) ← placeCard (fixture [item]) payer zone item
  let (s, deckTop) ← placeCard s opponent .deck red
  let start ← attacking s assassin
  let waiting ← runActions start (defend .defendDone :: passBoth)
  let target ← (waiting.combat.bind CombatChain.activeLink?).bind (·.attack)
  let ready ← runActions waiting (act (.activateAbility source 1 (some target)) :: passBoth)
  let link ← ready.combat.bind CombatChain.activeLink?
  let damaged ← runActions ready passBoth
  let done ← if item.id == PEN.PEN_142_R.id then some damaged else resolveSingleTrigger damaged
  let final ← done.combat.bind CombatChain.activeLink?
  return (ready.locate source).isNone &&
    linkAttackPower ready link == (if item.id == PEN.PEN_142_R.id then 4 else 3) &&
    (done.locate deckTop).isNone == (item.id == DYN.DYN_118.id) &&
    linkHasKeyword done final .goAgain == (item.id == DYN.DYN_117.id)

#guard [(DYN.DYN_117, ZoneKind.legs), (DYN.DYN_118, .head), (PEN.PEN_142_R, .permanent)].all
  fun (card, zone) => reaction card zone == some true

private def contract (card : CardDef) (first second : CardDef) : Option Bool := do
  let (s, tail) ← placeCard (fixture [card]) opponent .deck blue
  let (s, middle) ← placeCard s opponent .deck second
  let (s, top) ← placeCard s opponent .deck first
  let attacking ← attacking s card
  let hit ← runActions attacking (defend .defendDone :: passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger hit
  let wanted := if first.id != red.id then 0 else if second.id != red.id then 1 else 2
  let triggers := resolved.pendingTriggers
  let done ← if wanted == 0 then some resolved else do
    let queued ← runActions resolved (act (.pickTriggerStart payer) :: triggers.map (fun t => act (.pickTrigger t.id)))
    runActions queued (List.replicate wanted passBoth).flatten
  return triggers.length == wanted && controlledSilver done == wanted && (done.locate top).isNone &&
    (done.locate middle).isNone == (first.id == red.id) && done.locate tail == some (.player opponent .deck)

#guard [PEN.PEN_144_R, PEN.PEN_145_Y, PEN.PEN_146_B].all fun card =>
  [red, blue].all fun first => [red, blue].all fun second => contract card first second == some true

end FabTest.SilverRecoverySimulations
