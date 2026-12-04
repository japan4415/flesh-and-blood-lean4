module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.InducePanic

open Fab FabCards FabTest.CruSimulationFixtures

private def block := OMN.OMN_246_Y
private def strike : CardDef := {
  id := ⟨"Panic Fixture Attack"⟩, front := {
    name := "Panic Fixture Attack", types := [.action], subtypes := [.attack],
    power := some 4, cost := some { actionPoints := 1 } } }
private def handCard (id : String) (color : Option ColorStrip) : CardDef := {
  id := ⟨id⟩, front := { name := id, types := [.action], color } }
private def red := handCard "Panic Red" (some .red)
private def neutral := handCard "Panic Colorless" none
private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def panic (secondMatches : Bool) : Option Bool := do
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[block, strike, red, neutral]⟩, active := some payer, turn := 6
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((setup.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, attacking) ← placeInHand s payer strike
  let (s, second) ← placeInHand s payer (if secondMatches then red else neutral)
  let (s, defending) ← placeInHand s opponent block
  let (s, first) ← placeInHand s opponent red
  let (s, _) ← placeInHand s opponent neutral
  let attack ← runActions s (act payer (.playCard attacking) :: passBoth ++ passBoth)
  let defended ← runActions attack [act opponent (.defendCard defending), act opponent .defendDone]
  let choosing ← resolveSingleTrigger defended
  let sampled ← runActions choosing [act opponent (.pickMode 0)]
  let .chanceEffect _ _ _ _ modes :: _ := sampled.pending | none
  let choice ← modes.findIdx? fun
    | .prim (.privateCardMove (.revealRandomHandsByColor _ _ _ (some id))) => id == first
    | _ => false
  let (done, events) ← (step 64 sampled ⟨.chance, .pickMode choice⟩).toOption
  let relevant := events.filterMap fun
    | .revealed who card _ => some (true, who, card)
    | .discarded who card => some (false, who, card)
    | _ => none
  let revealed := [(true, opponent, first), (true, payer, second)]
  let discards := relevant.drop 2 |>.map (fun (isReveal, who, _) => (isReveal, who))
  return block.wfBool && modes.length == 2 && relevant.take 2 == revealed &&
    discards == ((false, opponent) :: (if secondMatches then [(false, payer)] else [])) &&
    !(done.zone (.player opponent .hand)).contains first &&
    ((done.zone (.player payer .hand)).contains second) == !secondMatches

#guard panic true == some true
#guard panic false == some true

end FabTest.InducePanic
