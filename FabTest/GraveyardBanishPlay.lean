module

import FabCards.HNT
import FabCards.OMN
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.OMN
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.GraveyardBanishPlay

open Fab FabCards FabTest.CruSimulationFixtures

private def cannon := SEA.SEA_084
private def bow := ARC.ARC_040
private def lure := OMN.OMN_241_B
private def setup := HNT.HNT_013_B
private def action (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩
    front := { name, color := some color, types := [.action], cost := some { actionPoints := 1 } } }
private def red := action "First red action" .red
private def otherRed := action "Second red action" .red
private def yellow := action "Yellow action" .yellow
private def trap : CardDef :=
  { id := ⟨"Fixture Trap"⟩
    front := {
      name := "Fixture Trap", types := [.defenseReaction], subtypes := [.trap]
      defense := some 2, cost := some {} } }
private def attack : CardDef :=
  { id := ⟨"Fixture attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack]
      power := some 5, cost := some { actionPoints := 1 } } }
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def opp (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[cannon, bow, lure, setup, red, otherRed, yellow, trap, attack]⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 10 }

private def passPriority (s : GameState) : Option GameState := do
  let action ← (legalActions s).find? (·.kind == .pass)
  runActions s [action]

private def passPair (s : GameState) : Option GameState := passPriority s >>= passPriority

private def harpoon (armed : Bool) : Option Bool := do
  let (s, device) ← placeCard board payer .weapon cannon
  let (s, _) ← placeCard s payer .weapon bow
  let (s, arrow) ← placeCard s payer .arsenal lure
  let (s, reject) ← placeCard s opponent .graveyard yellow
  let (s, other) ← placeCard s opponent .graveyard otherRed
  let (s, fromTheirGraveyard) ← placeCard s opponent .graveyard red
  let ready ← if armed then runActions s (act (.activateAbility device 0) :: passBoth) else some s
  let defending ← runActions ready (act (.playCard arrow) :: passBoth ++ passBoth)
  let hit ← runActions defending (opp .defendDone :: passBoth ++ passBoth)
  if !armed then return hit.pendingTriggers.isEmpty
  let selection ← resolveSingleTrigger hit
  let .chooseModal player _ _ _ modes _ :: _ := selection.pending | none
  let mode ← modes.findIdx? fun mode =>
    mode == .prim (.banishCardToPlay (.declared fromTheirGraveyard) .untilEndOfNextTurn)
  let done ← runActions selection [act (.pickMode mode)]
  let [newId] := done.zone (.player opponent .banished) | none
  let expiry : GameState := { done with turn := done.turn + 2 }
  return player == payer && modes.length == 2 && (done.cardDefOf? newId).any (·.id == red.id) &&
    (done.zone (.player opponent .graveyard)).contains reject &&
    (done.zone (.player opponent .graveyard)).contains other &&
    canPlayFromBanished done payer newId && !canPlayFromBanished done opponent newId &&
    done.activeEffects.any (fun effect =>
      effect.target == .obj newId && effect.endAfterTurnOf == some (payer, done.turn) &&
        !done.isScheduledEffectTurn effect && expiry.isScheduledEffectTurn effect)

#guard [true, false].all fun armed => harpoon armed == some true

private def closeCombat (s : GameState) : Nat → Option GameState
  | 0 => if s.combat.isNone then some s else none
  | count + 1 => if s.combat.isNone then some s else passPriority s >>= fun next => closeCombat next count

private def repeatTrap : Option Bool := do
  let s := { board with active := some opponent, pending := [.priority opponent 0] }
  let s := s.setPool opponent { actionPoints := 1, resources := 0 }
  let (s, incoming) ← placeInHand s opponent attack
  let (s, ability) ← placeInHand s payer setup
  let (s, target) ← placeCard s payer .graveyard trap
  let (s, reject) ← placeCard s payer .graveyard red
  let defending ← runActions s (opp (.playCard incoming) :: passBoth.reverse ++ passBoth.reverse)
  let defended ← runActions defending [act .defendDone]
  let reactions ← passPair defended
  let choosing ← runActions reactions [opp .pass]
  let good := act (.activateAbility ability 0 (some target))
  let bad := act (.activateAbility ability 0 (some reject))
  let activated ← runActions choosing [good]
  let banished ← passPair activated
  let [granted] := banished.zone (.player payer .banished) | none
  let reply ← if (legalActions banished).contains (act (.playCard granted)) then some banished
    else passPriority banished
  let announced ← runActions reply [act (.playCard granted)]
  let resolving ← passPair announced
  let closed ← closeCombat resolving 10
  let [again] := closed.zone (.player payer .banished) | none
  return !(legalActions choosing).contains bad && (reply.cardDefOf? granted).any (·.id == trap.id) &&
    (closed.cardDefOf? again).any (·.id == trap.id) && !canPlayFromBanished closed payer again

#guard repeatTrap == some true

end FabTest.GraveyardBanishPlay
