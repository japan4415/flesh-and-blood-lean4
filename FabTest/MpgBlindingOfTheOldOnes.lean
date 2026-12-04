module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.MpgBlindingOfTheOldOnes

open Fab FabCards FabTest.CruSimulationFixtures

private def blinding := MPG.MPG_026_R
private def hero (name : String) (supertypes : List Supertype) : CardDef := {
  id := ⟨name⟩, front := { name, types := [.hero], supertypes, intellect := some 4, life := some 30 } }
private def guardian := hero "Blinding test Guardian" [.class_ .guardian]
private def other := hero "Blinding test other hero" [.class_ .brute]
private def textCard : CardDef := {
  id := ⟨"Card affected by Blinding"⟩, front := {
    name := "Card affected by Blinding", types := [.action], cost := some { actionPoints := 1 },
    keywords := [.goAgain], playEffect := some { body := .prim (.gainLife .controller (.const 1)) } } }

private def initial : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[blinding, guardian, other, textCard]⟩, active := some payer,
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 6 }

private def hit (target : CardDef) : Option (GameState × ObjId × ObjId × ObjId) := do
  let (s, attacker) ← placeInHand initial payer blinding
  let (s, _) ← placeCard s opponent .hero target
  let (s, inHand) ← placeInHand s opponent textCard
  let (s, outside) ← placeCard s opponent .outside textCard
  let (s, ownedByAttacker) ← placeInHand s payer textCard
  let attack ← runActions s (⟨.player payer, .playCard attacker⟩ :: passBoth ++ passBoth)
  let damage ← runActions attack (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  return (damage, inHand, outside, ownedByAttacker)

private def blanksOnlyDuringTheNextGuardianTurn : Option Bool := do
  let (damage, inHand, outside, ownedByAttacker) ← hit guardian
  let resolved ← resolveSingleTrigger damage
  let starting := ({ resolved with active := some opponent, turn := resolved.turn + 1, phase := .startPhase }).startTurnEffects
  let extra : ContinuousEffect := {
    id := starting.nextTimestamp, source := inHand, controller := payer, target := .obj inHand,
    op := .grantKeyword .dominate, duration := .thisTurn, timestamp := ⟨starting.nextTimestamp⟩ }
  let granted := { starting with activeEffects := extra :: starting.activeEffects }
  let printed (s : GameState) (id : ObjId) := (s.cardDefOf? id).any (·.front.playEffect.isSome)
  return blinding.wfBool && damage.lifeOf opponent == 20 && printed resolved inHand &&
    !printed starting inHand && !printed starting outside && printed starting ownedByAttacker &&
    (granted.characteristics inHand).any (·.keywords.contains .dominate) &&
    (granted.characteristics inHand).all (fun card => !card.keywords.contains .goAgain) &&
    printed starting.finishTurnEffects inHand

private def noCrushAbilityAgainstAnotherClass : Option Bool := do
  let (damage, _, _, _) ← hit other
  return damage.lifeOf opponent == 20 && damage.pendingTriggers.isEmpty

#guard blanksOnlyDuringTheNextGuardianTurn == some true
#guard noCrushAbilityAgainstAnotherClass == some true

end FabTest.MpgBlindingOfTheOldOnes
