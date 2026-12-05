module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.Scour

open Fab FabCards FabTest.CruSimulationFixtures

private def scour := EVR.EVR_124_B

private def aura (name : String) (resources : Nat) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.aura], cost := some { actionPoints := 1, resources } } }

private def free := aura "Scour Free Aura" 0
private def paid := aura "Scour Costly Aura" 1
private def token : CardDef := {
  id := ⟨"Scour Token"⟩, front := { name := "Scour Token", types := [.token], subtypes := [.aura] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[scour, token, free, paid]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 1 }

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩
private def x (amount : Nat) := act (.pickVariableResources (some amount))
private def pick (id : Option ObjId) := act (.pickShuffleCard id)

private def resolvesDeclared (removeBeforeResolution : Bool) : Option Bool := do
  let (s, card) ← placeInHand board payer scour
  let (s, freeAura) ← placeCard s opponent .permanent free
  let (s, otherFree) ← placeCard s opponent .permanent free
  let (s, costlyAura) ← placeCard s opponent .permanent paid
  let (s, ownAura) ← placeCard s payer .permanent free
  let (s, tokenId) ← addObject s (.player opponent .permanent)
    { kind := .token token.id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ } .top
  let choosingHero ← runActions s [act (.playCard card)]
  let choosingX ← runActions choosingHero [act (.pickHeroTarget opponent)]
  let choosingTargets ← runActions choosingX [x 2]
  let .chooseShuffleCards _ 2 candidates [] _ _ :: _ := choosingTargets.pending | none
  let first ← runActions choosingTargets [pick (some tokenId)]
  let targets ← runActions first [pick (some freeAura)]
  let (stacked, declared) ← (step 64 targets (pick none)).toOption
  let layer ← (stacked.zone .stack).head?
  let resolving ← if removeBeforeResolution then
    (moveObj stacked freeAura (.player opponent .hand) .top false).map Prod.fst
    else some stacked
  let resolved ← runActions resolving passBoth
  return scour.wfBool && (runActions choosingHero [x 2]).isNone &&
    (runActions choosingX [x 3]).isNone && (runActions first [pick none]).isNone &&
    (runActions first [pick (some tokenId)]).isNone &&
    candidates.contains tokenId && candidates.contains freeAura && candidates.contains otherFree &&
    !candidates.contains costlyAura && !candidates.contains ownAura &&
    declared.contains (.targetedPermanent layer tokenId) && declared.contains (.targetedPermanent layer freeAura) &&
    (stacked.poolOf payer).resources == 0 && (resolved.obj? tokenId).isNone &&
    (resolved.zone (.player opponent .permanent)).contains costlyAura &&
    (resolved.zone (.player opponent .permanent)).contains otherFree &&
    (resolved.zone (.player payer .permanent)).contains ownAura &&
    resolved.lifeOf opponent == (if removeBeforeResolution then 29 else 28)

private def zeroStillTargetsHero : Option Bool := do
  let (s, card) ← placeInHand board payer scour
  let choosing ← runActions s [act (.playCard card), act (.pickHeroTarget payer)]
  let resolved ← runActions choosing ([x 0] ++ passBoth)
  return (runActions choosing [x 1]).isNone && resolved.lifeOf payer == 30 &&
    resolved.lifeOf opponent == 30 && (resolved.poolOf payer).resources == 2

#guard resolvesDeclared false == some true
#guard resolvesDeclared true == some true
#guard zeroStillTargetsHero == some true

end FabTest.Scour
