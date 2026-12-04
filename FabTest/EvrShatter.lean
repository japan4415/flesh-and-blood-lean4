module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrShatter

open Fab FabCards FabTest.CruSimulationFixtures

private def shatter := EVR.EVR_054_Y
private def weapon := { WTR.WTR_115 with front := { WTR.WTR_115.front with power := some 5 } }
private def equipment (name : String) (position : Subtype) (defense : Int) : CardDef := {
  id := ⟨name⟩, front := { name, types := [.equipment], subtypes := [position], defense := some defense } }
private def low := equipment "Low defense armor" .head 1
private def equal := equipment "Equal defense armor" .chest 2

private def setup : GameState :=
  let state : GameState := {
    config := .ccDuel, cards := ⟨[weapon, shatter, low, equal]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((state.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }

private def own (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def result (replace : Bool) : Option Bool := do
  let (s, source) ← placeCard setup payer .weapon weapon
  let (s, reaction) ← placeInHand s payer shatter
  let (s, lowArmor) ← placeCard s opponent .head low
  let (s, equalArmor) ← placeCard s opponent .chest equal
  let defending ← runActions s (own (.attackWeapon source) :: passBoth ++ passBoth)
  let reactionStep ← runActions defending ([⟨.player opponent, .defendCard lowArmor⟩,
    ⟨.player opponent, .defendCard equalArmor⟩, ⟨.player opponent, .defendDone⟩] ++ passBoth)
  let modified ← runActions reactionStep ([own (.playCard reaction), own (.pickWeaponTarget source)] ++ passBoth)
  let offered ← runActions modified passBoth
  let actions := legalActions offered
  let selected := if replace then some lowArmor.n else none
  let done ← runActions offered [own (.pickReplacement selected)]
  let link ← done.combat.bind CombatChain.activeLink?
  return shatter.wfBool && actions.contains (own (.pickReplacement (some lowArmor.n))) &&
    !actions.contains (own (.pickReplacement (some equalArmor.n))) &&
    (done.zone (.player opponent .graveyard)).any
      (fun id => (done.cardDefOf? id).any (·.id == low.id)) == replace &&
    done.lifeOf opponent == (if replace then 20 else 18) && link.hit == !replace

#guard result true == some true
#guard result false == some true

end FabTest.EvrShatter
