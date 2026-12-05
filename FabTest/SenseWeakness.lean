module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SenseWeakness

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (guardian : Bool) : CardDef := {
  id := ⟨if guardian then "Sense Guardian fixture" else "Sense generic fixture"⟩
  front := {
    name := if guardian then "Sense Guardian fixture" else "Sense generic fixture"
    types := [.action], subtypes := [.attack], power := some 5
    supertypes := if guardian then [.class_ .guardian] else []
    cost := some { actionPoints := 1 } } }

private def guardCard : CardDef := {
  id := ⟨"Sense defending fixture"⟩
  front := { name := "Sense defending fixture", types := [.block], defense := some 2 } }

private def shield : CounterKind := .named "fixture shield"

private def ally : CardDef := {
  id := ⟨"Sense Ally fixture"⟩
  front := {
    name := "Sense Ally fixture", types := [.action], subtypes := [.ally], life := some 5
    abilities := [.static_ none .self_ (.preventOwnDamageWithCounter shield 2)] } }

private def scenario (guardian defend : Bool) : Option Bool := do
  let card := strike guardian
  let s : GameState := {
    config := .ccDuel, cards := ⟨[PEN.PEN_021_B, card, guardCard, ally]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent]
    phase := .actionPhase, pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }
  let (s, boost) ← placeInHand s payer PEN.PEN_021_B
  let (s, attack) ← placeInHand s payer card
  let (s, guardId) ← placeInHand s opponent guardCard
  let (s, enemy) ← placeCard s opponent .permanent ally
  let (s, guarded) ← placeCard s opponent .permanent ally
  let (s, own) ← placeCard s payer .permanent ally
  let s := updateSingleObject s guarded (·.addCounterVal shield 1)
  let live ← runActions s (⟨.player payer, .playCard boost⟩ :: passBoth)
  let aim : Action := ⟨.player payer, .pickHeroTarget opponent⟩
  let attacking ← runActions live (⟨.player payer, .playCard attack⟩ :: aim :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let cards : List Action := if defend then [⟨.player opponent, .defendCard guardId⟩] else []
  let hit ← runActions attacking (cards ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let settled ← if guardian then resolveSingleTrigger hit else some hit
  let physical := (if guardian then 6 else 5) - if defend then 2 else 0
  let life (id : ObjId) := (livingPermanent? settled id).map Prod.snd
  let plainLife := if !guardian then some 5 else if defend then some 1 else none
  let shieldedLife := if !guardian then 5 else if defend then 3 else 1
  return PEN.PEN_021_B.wfBool && linkAttackPower attacking link == (if guardian then 6 else 5) &&
    linkHasKeyword attacking link .dominate == guardian &&
    settled.lifeOf opponent == 30 - Int.ofNat physical && life enemy == plainLife &&
    life guarded == some shieldedLife && life own == some 5 &&
    (settled.obj? guarded).any (fun object => object.counterCount shield == if guardian then 0 else 1) &&
    settled.pendingTriggers.isEmpty

#guard [false, true].all fun guardian => [false, true].all fun defend => scenario guardian defend == some true

end FabTest.SenseWeakness
