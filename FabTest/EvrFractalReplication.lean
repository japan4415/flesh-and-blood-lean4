module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrFractalReplication

open Fab FabCards FabTest.CruSimulationFixtures

private def fractal := EVR.EVR_138_R
private def donor (name : String) (power defense : Int) (abilities : List Ability := []) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.attack], supertypes := [.class_ .illusionist],
    power := some power, defense := some defense, abilities } }

private def largePower := donor "High base power" 7 3 [
  .triggered .onPlay false none none { body := .prim (.gainLife .controller (.const 100)) },
  .triggered .onAttack false none none { body := .prim (.gainLife .controller (.const 1)) } ]
private def largeDefense := donor "High base defense" 4 5
private def attack := WTR.WTR_159_R

private def setup : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[fractal, largePower, largeDefense, attack]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1 }

private def chainCard (s : GameState) (owner : PlayerId) (card : CardDef) : Option (GameState × ObjId) :=
  addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ card.id, owner, controller := owner, timestamp := ⟨s.nextTimestamp⟩ } .top

private def abilitiesAndSeparateMaxima : Option Bool := do
  let (s, gain) ← placeInHand setup payer fractal
  let (s, power) ← chainCard s payer largePower
  let (s, defense) ← chainCard s opponent largeDefense
  let first : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some power,
    attackLki := captureLki s power payer, defending := [defense] }
  let s := { s with combat := some { step := .resolution, links := [first] } }
  let paid ← runActions s [⟨.player payer, .playCard gain⟩]
  let onStack ← (paid.zone .stack).head?
  let live ← paid.characteristics onStack
  let attack ← runActions paid passBoth
  let active ← attack.combat.bind CombatChain.activeLink?
  let result ← resolveSingleTrigger attack
  return fractal.wfBool && live.basePower == some (7 : Int) && live.baseDefense == some (5 : Int) &&
    paid.pendingTriggers.isEmpty && linkAttackPower attack active == 7 &&
    result.lifeOf payer == 21

private def emptyChainHasZeroProperties : Option Bool := do
  let (s, id) ← placeInHand setup payer fractal
  let card ← s.characteristics id
  return card.basePower == some (0 : Int) && card.baseDefense == some (0 : Int)

private def gainsAbilitiesWhenDefending : Option Bool := do
  let (s, card) ← placeInHand setup opponent fractal
  let (s, attacker) ← chainCard s payer largePower
  let (s, teammate) ← placeInHand s opponent largeDefense
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some attacker,
    attackLki := captureLki s attacker payer }
  let start := { s with
    combat := some { step := .defend, links := [link] }, pending := [.defendPick opponent] }
  let choose (move : ActionKind) : Action := ⟨.player opponent, move⟩
  let defended ← runActions start [choose (.defendCard teammate), choose (.defendCard card), choose .defendDone]
  let active ← defended.combat.bind CombatChain.activeLink?
  let copied ← active.defending.find? (fun id => (defended.cardDefOf? id).any (·.id == fractal.id))
  let live ← defended.characteristics copied
  let face ← defended.objectFace? copied
  return live.basePower == some (7 : Int) && live.baseDefense == some (5 : Int) &&
    face.abilities.any (fun | .triggered .onAttack _ _ _ _ => true | _ => false) &&
    defended.lifeOf opponent == 20

#guard gainsAbilitiesWhenDefending == some true

#guard abilitiesAndSeparateMaxima == some true
#guard emptyChainHasZeroProperties == some true

end FabTest.EvrFractalReplication
