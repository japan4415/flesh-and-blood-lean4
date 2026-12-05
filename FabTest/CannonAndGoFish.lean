module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.CannonAndGoFish

open Fab FabCards FabTest.CruSimulationFixtures

private def cannon := SEA.SEA_084
private def gold := DYN.DYN_243
private def hero : CardDef :=
  { id := ⟨"Fixture hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 30, intellect := some 4 } }

private def handCard (name : String) (color : ColorStrip) (attack : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, color := some color, types := [.action], subtypes := if attack then [.attack] else [] } }

private def actionCard := handCard "Fixture action" .red false
private def attackCard := handCard "Fixture attack" .blue true
private def yellow := handCard "Fixture yellow" .yellow true

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: cannon :: gold :: cards⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 10, actionPoints := 2 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  return s

private def fish (arrow matching other : CardDef) (activate selectMatch : Bool) : Option Bool := do
  let s ← board [arrow, matching, other]
  let (s, weapon) ← placeCard s payer .weapon cannon
  let (s, first) ← placeInHand s opponent matching
  let (s, second) ← placeInHand s opponent other
  let (s, attack) ← placeCard s payer .arsenal arrow
  let armed ← if activate then
    runActions s (act (.activateAbility weapon 0) :: passBoth)
    else some s
  let entered ← runActions armed (act (.playCard attack) :: passBoth ++ passBoth)
  let hit ← runActions entered (defend .defendDone :: passBoth ++ passBoth)
  let selection ← resolveSingleTrigger hit
  let .chooseShuffleCards player 1 candidates _ _ (some choice) :: _ := selection.pending | none
  let chosen := if selectMatch then first else second
  let disclosed := if selectMatch then matching else other
  let undisclosed := if selectMatch then second else first
  let selecting ← runActions selection [⟨.player player, .pickShuffleCard (some chosen)⟩]
  let (result, events) ← (step 64 selecting ⟨.player player, .pickShuffleCard none⟩).toOption
  let ownHand := Zone.player opponent .hand
  return armed.cannonActivatedThisTurn.contains payer == activate &&
    player == (if activate then payer else opponent) &&
    choice.viewedCards == (if activate then some (s.zone ownHand) else none) &&
    candidates.contains first && candidates.contains second &&
    events.contains (.revealed opponent chosen disclosed.id) &&
    events.all (fun | .revealed _ id _ => id != undisclosed | _ => true) &&
    (result.zone ownHand).contains chosen == !selectMatch &&
    (result.zone ownHand).contains undisclosed &&
    controlledPermanentCount result payer gold.id == (if selectMatch then 1 else 0)

#guard [
  (SEA.SEA_085_R, actionCard, attackCard), (SEA.SEA_086_R, attackCard, actionCard),
  (SEA.SEA_089_B, attackCard, actionCard), (SEA.SEA_090_B, actionCard, attackCard),
  (SEA.SEA_091_B, yellow, attackCard)
].all fun (arrow, eligible, other) => [true, false].all fun activate => [true, false].all fun matchChosen =>
  fish arrow eligible other activate matchChosen == some true

end FabTest.CannonAndGoFish
