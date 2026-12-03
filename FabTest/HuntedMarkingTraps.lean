module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.HuntedMarkingTraps

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (qualifies : Bool) : CardDef :=
  { id := ⟨"Fixture colored attack"⟩
    front := {
      name := "Fixture colored attack", types := [.action], subtypes := [.attack], power := some 4,
      cost := some { actionPoints := 1 }, color := some (if qualifies then .red else .blue),
      keywords := if qualifies then [.goAgain] else [] } }

private def boostReaction : CardDef :=
  { id := ⟨"Fixture attack reaction"⟩
    front := {
      name := "Fixture attack reaction", types := [.attackReaction], cost := some {},
      playEffect := some { body := .grant (.liveAttacks .any) (.addPower (.const 2)) .thisChainLink } } }

private def redInstant : CardDef :=
  { id := ⟨"Fixture red instant"⟩
    front := { name := "Fixture red instant", types := [.instant], color := some .red, cost := some {} } }

private def hero (isArakni : Bool) : CardDef :=
  { id := ⟨"Fixture hero"⟩
    front := { name := if isArakni then "Arakni, Web of Deceit" else "Fixture hero", types := [.hero] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [boostReaction, redInstant]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def defend (card : CardDef) (qualifies : Bool) : Option Bool := do
  let attacking := attack qualifies
  let (s, defender) ← placeInHand (board [card, attacking]) opponent card
  let (s, attacker) ← placeInHand s payer attacking
  let (s, booster) ← placeInHand s payer boostReaction
  let ready ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  let reactionPhase ← runActions ready ([other .defendDone] ++ passBoth)
  let worked ← if qualifies then runActions reactionPhase (act (.playCard booster) :: passBoth) else some reactionPhase
  let defended ← runActions worked ([act .pass, other (.playCard defender)] ++ passBoth.reverse)
  let done ← if qualifies then resolveSingleTrigger defended else some defended
  let lifeTrap := card.id == HNT.HNT_052_R.id
  return card.front.wfBool && done.pendingTriggers.isEmpty &&
    isPlayerMarked done payer == (qualifies && !lifeTrap) &&
    done.lifeOf payer == (if qualifies && lifeTrap then 19 else 20)

#guard [HNT.HNT_052_R, HNT.HNT_162_R, HNT.HNT_191_R, HNT.HNT_214_R].all fun card =>
  [true, false].all fun qualifies => defend card qualifies == some true

private def hunt (respond : Bool) : Option Bool := do
  let card := HNT.HNT_161_R
  let (s, attackId) ← placeInHand (board [card]) payer card
  let (s, red) ← placeInHand s payer redInstant
  let attacking ← runActions s (act (.playCard attackId) :: passBoth)
  let [trigger] := attacking.pendingTriggers | none
  let stacked ← runActions attacking [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let actions := if respond then act (.playCard red) :: passBoth else []
  let finished ← runActions stacked (actions ++ passBoth)
  return card.front.wfBool && isPlayerMarked finished opponent == respond

#guard [true, false].all fun respond => hunt respond == some true

private def proclaim (isArakni : Bool) : Option Bool := do
  let card := HNT.HNT_165_R
  let avatar := hero isArakni
  let (s, _) ← placeCard (board [card, avatar]) opponent .hero avatar
  let (s, hand) ← placeInHand s payer card
  let aimed ← runActions s [act (.playCard hand)]
  let done ← runActions aimed (act (.pickHeroTarget opponent) :: passBoth)
  return card.front.wfBool && isPlayerMarked done opponent &&
    (done.poolOf payer).resources == (s.poolOf payer).resources + (if isArakni then 1 else 0)

#guard [true, false].all fun isArakni => proclaim isArakni == some true

end FabTest.HuntedMarkingTraps
