module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoSearches

open Fab FabCards FabTest.CruSimulationFixtures

private def evo (cost : Nat) : CardDef := {
  id := ⟨"Search Evo fixture " ++ toString cost⟩
  front := {
    name := "Search Evo fixture " ++ toString cost
    types := [.action, .equipment], subtypes := [.evo, .arms]
    cost := some { actionPoints := 1, resources := cost } } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[PEN.PEN_062_R, PEN.PEN_067_B, ARC.ARC_036_R, evo 0, evo 1, evo 2]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def architect (equipped accept : Bool) : Option Bool := do
  let (s, held) ← placeCard board payer .banished PEN.PEN_062_R
  let (s, _) ← if equipped then placeCard s payer .arms (evo 0) else some (s, held)
  let (s, zero) ← placeCard s payer .deck (evo 0)
  let (s, one) ← placeCard s payer .deck (evo 1)
  let (s, two) ← placeCard s payer .deck (evo 2)
  let allowed := { s with boostBanishedThisTurn := [(held, PEN.PEN_062_R.front)] }
  let attack ← runActions allowed (act (.playCard held) :: passBoth)
  let choosing ← resolveSingleTrigger attack
  let choices := legalActions choosing
  let selected ← if accept then runActions choosing [pick (some zero)] else some choosing
  let (moved, events) ← (step 64 selected (pick none)).toOption
  let deck := moved.zone (.player payer .deck)
  let shuffled ← runActions moved [⟨.chance, .shuffleOrder deck.reverse⟩]
  let found := (shuffled.zone (.player payer .banished)).find? fun id =>
    (shuffled.cardDefOf? id).any (·.id == (evo 0).id)
  return PEN.PEN_062_R.wfBool && !canPlayCard s payer held &&
    choices.contains (pick (some zero)) && choices.contains (pick (some one)) == equipped &&
    !choices.contains (pick (some two)) && found.isSome == accept &&
    found.all (fun id => events.contains (.banished payer id false (some payer))) &&
    shuffled.zone (.player payer .deck) == deck.reverse

#guard [false, true].all fun equipped => [false, true].all fun accept => architect equipped accept == some true

private def moduleTest (keep findDriver : Bool) : Option Bool := do
  let (s, held) ← placeInHand board payer PEN.PEN_067_B
  let (s, driver) ← placeCard s payer .deck ARC.ARC_036_R
  let (s, other) ← placeCard s payer .deck (evo 0)
  let cast ← runActions s (act (.playCard held) :: passBoth ++ [act (.pickMay false)])
  let item ← (cast.zone (.player payer .permanent)).head?
  let (upkeep, _) ← (advance 64 { cast with
    phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption
  let [trigger] := upkeep.pendingTriggers | none
  let resolved ← runActions upkeep [
    act (.pickTriggerStart payer), act (.pickTrigger trigger.id), act (.pickMode (if keep then 0 else 1))]
  if keep then
    let choosing ← runActions resolved (act (.activateAbility item 1 none) :: passBoth)
    let options := legalActions choosing
    let selected ← if findDriver then runActions choosing [pick (some driver)] else some choosing
    let moving ← runActions selected [pick none]
    let shuffled ← runActions moving [⟨.chance, .shuffleOrder (moving.zone (.player payer .deck)).reverse⟩]
    let drivers := controlledPermanentCount shuffled payer ARC.ARC_036_R.id
    return PEN.PEN_067_B.wfBool && (cast.obj? item).any (fun obj => obj.counterCount .steam == 1) &&
      options.contains (pick (some driver)) && !options.contains (pick (some other)) &&
      (shuffled.obj? item).any (fun obj => obj.tapped && obj.counterCount .steam == 0) &&
      drivers == (if findDriver then 1 else 0)
  else return (resolved.obj? item).isNone

#guard [false, true].all fun keep => [false, true].all fun findDriver => moduleTest keep findDriver == some true

end FabTest.EvoSearches
