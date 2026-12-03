module

import FabCards.HNT
import FabCards.HVY
import FabCards.MPW
import FabCards.OMN
import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.HVY
meta import FabCards.MPW
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.TargetsAndAttackEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def hero : CardDef :=
  { id := ⟨"Fixture hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 40, intellect := some 4 } }

private def board (cards : List CardDef) : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨plain :: hero :: cards⟩,
    turn := 5, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 9 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  return s

private def attack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def dragonFire (draconic : Bool) : Option Bool := do
  let base := HNT.HNT_075_R
  let card := if draconic then
    { base with front := { base.front with supertypes := .talent .draconic :: base.front.supertypes } }
    else base
  let s ← board [card]
  let [target] := s.zone (.player opponent .hero) | none
  let declared ← attack s card
  let [trigger] := declared.pendingTriggers | none
  let ready ← runActions declared ([act (.pickTriggerStart payer),
    act (.pickTrigger trigger.id none (some target))] ++ passBoth)
  return ready.lifeOf opponent == (if draconic then 38 else 40)

#guard [true, false].all fun draconic => dragonFire draconic == some true

private def wardTrigger (card : CardDef) (power choose : Bool) : Option Bool := do
  let s ← board [card]
  let (s, ward) ← placeInHand s payer card
  let attacking ← attack s plain
  let original ← attacking.combat.bind CombatChain.activeLink?
  let id ← original.attack
  let entered ← runActions attacking (act (.playCard ward) :: passBoth)
  let [trigger] := entered.pendingTriggers | none
  let ready ← runActions entered ([act (.pickTriggerStart payer),
    act (.pickTrigger trigger.id none (if choose then some id else none))] ++ passBoth)
  let finished ← ready.combat.bind CombatChain.activeLink?
  return controlledPermanentCount ready payer card.id == 1 &&
    linkAttackPower ready finished == linkAttackPower attacking original + (if choose && power then 1 else 0) &&
    linkHasKeyword ready finished .goAgain == (choose && !power)

#guard [true, false].all fun choose =>
  wardTrigger OMN.OMN_036_B true choose == some true && wardTrigger OMN.OMN_037_B false choose == some true

private def familiar (card prize : CardDef) (cardClass : ClassType) (qualifies : Bool) : Option Bool := do
  let blocker : CardDef := {
    plain with
    id := ⟨"Fixture group blocker"⟩
    front := { plain.front with supertypes := if qualifies then [.class_ cardClass] else [.generic] } }
  let s ← board [card, blocker, prize]
  let (s, first) ← placeInHand s opponent blocker
  let (s, second) ← placeInHand s opponent blocker
  let attacking ← attack s card
  let defending ← runActions attacking passBoth
  let blocked ← runActions defending [defend (.defendCard first), defend (.defendCard second), defend .defendDone]
  let finished ← if qualifies then resolveSingleTrigger blocked else some blocked
  return blocked.pendingTriggers.length == (if qualifies then 1 else 0) &&
    controlledPermanentCount finished payer prize.id == (if qualifies then 1 else 0)

#guard [true, false].all fun qualifies =>
  familiar SUP.SUP_142_R TCC.TCC_107 .brute qualifies == some true &&
  familiar SUP.SUP_185_R SUP.SUP_239 .guardian qualifies == some true

private def agilityReward (controlToken : Bool) : Option Bool := do
  let card := HVY.HVY_161_R
  let agility := HVY.HVY_240
  let s ← board [card, agility]
  let (s, id) ← placeInHand s opponent card
  let s ← if controlToken then
    (addObject s (.player opponent .permanent)
      { kind := .token agility.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ }).map Prod.fst
    else some s
  let attacking ← attack s plain
  let defending ← runActions attacking passBoth
  let blocked ← runActions defending [defend (.defendCard id), defend .defendDone]
  let finished ← resolveSingleTrigger blocked
  return finished.lifeOf payer == (if controlToken then 39 else 40)

#guard [true, false].all fun present => agilityReward present == some true

private def thwart : Option Bool := do
  let sword := WTR.WTR_115
  let card := MPW.MPW_145_Y
  let s ← board [card, sword]
  let (s, weapon) ← placeCard s payer .weapon sword
  let (s, blocker) ← placeInHand s opponent card
  let s := updateSingleObject s weapon (·.addCounterVal .plusOnePower 2)
  let defending ← runActions s (act (.attackWeapon weapon) :: passBoth ++ passBoth)
  let blocked ← runActions defending [defend (.defendCard blocker), defend .defendDone]
  let finished ← resolveSingleTrigger blocked
  let link ← finished.combat.bind CombatChain.activeLink?
  return (finished.obj? weapon).any (fun obj => obj.counterCount .plusOnePower == 0) &&
    linkAttackPower finished link == sword.front.power.getD 0

#guard thwart == some true

private def emboldened : Option Bool := do
  let s ← board [PEN.PEN_290_Y]
  let without := modifiedCardPlayCost s opponent PEN.PEN_290_Y
  let withCheer := modifiedCardPlayCost { s with crowdResponsesThisTurn := [(opponent, .cheer)] }
    opponent PEN.PEN_290_Y
  let withBoo := modifiedCardPlayCost { s with crowdResponsesThisTurn := [(opponent, .boo)] }
    opponent PEN.PEN_290_Y
  return without.resources == 3 && withCheer.resources == 0 && withBoo.resources == 3

#guard emboldened == some true

end FabTest.TargetsAndAttackEffects
