module

import FabCards.IAR
import FabCards.MPG
import FabCards.OMN
import FabCards.PEN
import FabCards.SEA
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.MPG
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabCards.SEA
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.TurnAuraPayoffs

open Fab FabCards FabTest.CruSimulationFixtures

private def filler : CardDef :=
  { id := ⟨"turn-aura-filler"⟩
    front := {
      name := "Fixture card", types := [.action], subtypes := [.attack],
      power := some 3, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨filler :: cards⟩, turn := 4, active := some payer,
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, source) ← placeInHand s payer card
  runActions s (act (.playCard source) :: passBoth)

private def settle (s : GameState) (target : Option PlayerId := none) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  let chosen ← runActions s [act (.pickTriggerStart trigger.controller), act (.pickTrigger trigger.id target)]
  if !(chosen.zone .stack).isEmpty && chosen.pending.head?.any (fun | .priority .. => true | _ => false) then
    runActions chosen passBoth
  else some chosen

private def begin (s : GameState) (triggerFrame : Frame) : Option GameState :=
  let phases := if triggerFrame == .actionPhaseStart payer then [triggerFrame]
    else [triggerFrame, .actionPhaseStart payer]
  (advance 64 { s with pending := phases } []).toOption.map Prod.fst

private def soulBlessing (card : CardDef) (token : Option CardDef) : Option Bool := do
  let waiting ← cast (board (card :: token.toList)) card
  let [aura] := waiting.zone (.player payer .permanent) | none
  let (waiting, ours) ← placeInHand waiting payer filler
  let (waiting, theirs) ← placeInHand waiting opponent filler
  let moveToSoul (player : PlayerId) (id : ObjId) :=
    .run player id false [] [Effect.prim (.moveCard .self_ .soul .top false)]
  let put (player : PlayerId) (id : ObjId) :=
    (advance 64 { waiting with pending := [moveToSoul player id, .flushTriggers, .priority payer 0] } []).toOption.map Prod.fst
  let unrelated ← put opponent theirs
  let matching ← put payer ours
  let rewarded ← settle matching
  let up ← begin rewarded (.startPhaseWork payer)
  let finished ← settle up
  let rewards := rewarded.zone (.player payer .permanent)
  return card.front.wfBool && unrelated.pendingTriggers.isEmpty &&
    token.all (fun expected => rewards.any (fun id => (rewarded.cardDefOf? id).any (·.id == expected.id))) &&
    (rewarded.lifeOf payer == if token.isNone then 31 else 30) &&
    finished.pendingTriggers.isEmpty && finished.locate aura == some (.player payer .soul) &&
    (finished.zone (.player payer .soul)).any (fun id => (finished.cardDefOf? id).any (·.id == card.id))

#guard soulBlessing PEN.PEN_181_Y (some DTD.DTD_232) == some true
#guard soulBlessing OMN.OMN_244_Y none == some true
#guard soulBlessing IAR.IAR_258_Y (some DYN.DYN_244) == some true

private def crowd (card : CardDef) (response : CrowdResponse) : Option Bool := do
  let entry ← cast (board [card]) card
  let entering ← settle entry
  let [aura] := entering.zone (.player payer .permanent) | none
  let up ← begin { entering with crowdResponsesThisTurn := [] } (.startPhaseWork payer)
  let leaving ← settle up
  let departed ← settle leaving
  return card.front.wfBool && entering.crowdResponsesThisTurn.contains (payer, response) &&
    departed.crowdResponsesThisTurn.contains (payer, response) && departed.locate aura == none

#guard crowd SUP.SUP_055_B .cheer == some true
#guard crowd SUP.SUP_117_B .boo == some true

private def cog (crank keep : Bool) : Option Bool := do
  let card := SEA.SEA_021_B
  let offered ← cast (board [card]) card
  let installed ← runActions offered [act (.pickMay crank)]
  let [id] := installed.zone (.player payer .permanent) | none
  let up ← begin installed (.startPhaseWork payer)
  let instruction ← settle up
  let finished ← runActions instruction [act (.pickMode (if keep then 0 else 1))]
  return card.front.wfBool &&
    (installed.obj? id).any (fun obj => obj.counterCount .steam == if crank then 1 else 2) &&
    (finished.locate id).isSome == keep &&
    (finished.obj? id).all (fun obj => obj.counterCount .steam == if crank then 0 else 1)

#guard [false, true].all fun crank => [false, true].all fun keep => cog crank keep == some true

private def drawCrowd : Option Bool := do
  let card := MPG.MPG_044_B
  let guardian : CardDef :=
    { filler with
      id := ⟨"turn-aura-guardian"⟩
      front := { filler.front with name := "Fixture Guardian attack", supertypes := [.class_ .guardian] } }
  let (s, _) ← placeCard (board [card, guardian]) payer .deck filler
  let (s, _) ← placeCard s opponent .deck filler
  let draw ← cast s card
  let drawn ← settle draw
  let [aura] := drawn.zone (.player payer .permanent) | none
  let [own] := drawn.zone (.player payer .hand) | none
  let up ← begin drawn (.actionPhaseStart payer)
  let prepared ← settle up
  let (prepared, attack) ← placeInHand prepared payer guardian
  let attacking ← runActions prepared (act (.playCard attack) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return card.front.wfBool && drawn.locate own == some (.player payer .hand) &&
    (drawn.zone (.player opponent .hand)).length == 1 && prepared.locate aura == none &&
    linkAttackPower attacking link == 6

#guard drawCrowd == some true

private def skybreaker : Option Bool := do
  let card := PEN.PEN_217_Y
  let onEntry ← cast (board [card, TCC.TCC_105]) card
  let created ← settle onEntry
  let up ← begin created (.actionPhaseStart payer)
  let again ← settle up
  let count (s : GameState) :=
    (s.zone (.player payer .permanent)).countP (fun id => (s.cardDefOf? id).any (·.id == TCC.TCC_105.id))
  return card.front.wfBool && count created == 2 && count again == 4

#guard skybreaker == some true

private def voltaris : Option Bool := do
  let card := PEN.PEN_237_B
  let onEntry ← cast (board [card]) card
  let entered ← settle onEntry (some opponent)
  let [aura] := entered.zone (.player payer .permanent) | none
  let up ← begin entered (.actionPhaseStart payer)
  let removed ← settle up
  let done ← settle removed (some payer)
  return card.front.wfBool && entered.lifeOf opponent == 29 &&
    done.lifeOf payer == 29 && done.lifeOf opponent == 29 && done.locate aura == none

#guard voltaris == some true

end FabTest.TurnAuraPayoffs
