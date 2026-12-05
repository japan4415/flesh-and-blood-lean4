module

import FabCards.OUT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.Lobotomy

open Fab FabCards FabTest.CruSimulationFixtures

private def card := PEN.PEN_141_R

private def hero : CardDef := {
  id := ⟨"Lobotomy fixture hero"⟩
  front := {
    name := "Fixture Hero", types := [.hero], life := some 30,
    abilities := [.activated .instant false {} [] none false { body := .prim (.gainLife .controller (.const 1)) }] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (accept : Bool) : Option Bool := do
  let base : GameState := {
    config := .ccDuel, cards := ⟨[card, hero, OUT.OUT_007, OUT.OUT_005]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((base.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, ownHero) ← placeCard s payer .hero hero
  let (s, otherHero) ← placeCard s opponent .hero hero
  let (s, _) ← placeCard s payer .inventory OUT.OUT_007
  let (s, unrelated) ← placeCard s payer .inventory OUT.OUT_005
  let (s, attack) ← placeInHand s payer card
  let entering ← runActions s (act (.playCard attack) :: passBoth)
  let choosing ← resolveSingleTrigger entering
  let .chooseModal _ _ _ _ choices _ :: _ := choosing.pending | none
  let chosen ← runActions choosing [act (.pickMode (if accept then 1 else 0))]
  let hit ← runActions chosen (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let resolved ← resolveSingleTrigger hit
  let closed := (closeCombatChainStep resolved).1
  let start := ({ closed with active := some opponent, phase := .startPhase, turn := 4 }).startTurnEffects
  let action :=
    { start.startActionPhaseEffects opponent with phase := .actionPhase, pending := [.priority opponent 0] }
  let after := { action.expireEffects .thisActionPhase with phase := .endPhase }
  let abilities (s : GameState) (id : ObjId) := (s.objectFace? id).map (·.abilities)
  let canActivate := (legalActions action).contains ⟨.player opponent, .activateAbility otherHero 0⟩
  return card.wfBool && choices.length == 2 && (chosen.zone (.player payer .inventory)).contains unrelated &&
    (chosen.zone (.player payer .weapon)).any (fun id => (chosen.cardDefOf? id).any (·.id == OUT.OUT_007.id)) == accept &&
    resolved.lifeOf opponent == 27 && abilities resolved otherHero == some hero.front.abilities &&
    abilities start otherHero == some hero.front.abilities &&
    abilities action otherHero == some (if accept then [] else hero.front.abilities) && canActivate == !accept &&
    abilities action ownHero == some hero.front.abilities && abilities after otherHero == some hero.front.abilities

#guard scenario true == some true
#guard scenario false == some true

end FabTest.Lobotomy
