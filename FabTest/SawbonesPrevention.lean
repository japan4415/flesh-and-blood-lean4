module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.SawbonesPrevention

open Fab FabCards FabTest.CruSimulationFixtures

private def setup (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 5, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 1 }

private def execute (s : GameState) (effect : Effect) : Option (GameState × List Event) :=
  (advance 64 { s with pending := [.run opponent ⟨999⟩ false [] [effect], .flushTriggers, .priority payer 0] } []).toOption

private def harm (target : Option ObjId) : Effect :=
  match target with
  | some id => .prim (.dealDamageToLiving .physical (.declared id) (.const 1))
  | none => .prim (.dealDamage .arcane (.seated payer) (.const 1))

private def sharedShield (pirateFirst : Bool) : Option Bool := do
  let sawbones := SEA.SEA_264_Y
  let nonPirate : CardDef := {
    id := ⟨"Sawbones Test Nonpirate"⟩
    front := { name := "Sawbones Test Nonpirate", types := [.action], subtypes := [.ally], life := some 3 } }
  let (s, medic) ← placeCard (setup [sawbones, nonPirate]) payer .permanent sawbones
  let (s, other) ← placeCard s payer .permanent nonPirate
  let protected ← runActions s (⟨.player payer, .activateAbility medic 1⟩ :: passBoth)
  let unpreventable := Effect.prim (.dealDamage .arcane (.seated payer) (.const 1) false)
  let (hurt, _) ← execute protected unpreventable
  let (unprotectedAlly, _) ← execute hurt (harm (some other))
  let (first, _) ← execute unprotectedAlly (harm (if pirateFirst then some medic else none))
  let (second, _) ← execute first (harm (if pirateFirst then none else some medic))
  return sawbones.wfBool && (protected.obj? medic).any (·.tapped) &&
    (unprotectedAlly.characteristics other).any (·.life == some 2) &&
    unprotectedAlly.activeReplacements.length == 1 && first.activeReplacements.isEmpty &&
    first.lifeOf payer == 19 && (first.characteristics medic).any (·.life == some 2) &&
    second.lifeOf payer == (if pirateFirst then 18 else 19) &&
    (second.characteristics medic).any (·.life == some (if pirateFirst then 2 else 1))

#guard sharedShield true == some true
#guard sharedShield false == some true

private def counterOrder (sawbonesFirst : Bool) : Option Bool := do
  let sawbones := SEA.SEA_264_Y
  let endurance := CounterKind.named "endurance"
  let pirate : CardDef := {
    id := ⟨"Sawbones Test Armored Ally"⟩
    front := { name := "Sawbones Test Armored Ally", types := [.action], subtypes := [.ally],
      life := some 3, supertypes := [.class_ .pirate],
      abilities := [.static_ none .self_ (.preventOwnDamageWithCounter endurance 1)] } }
  let (s, medic) ← placeCard (setup [sawbones, pirate]) payer .permanent sawbones
  let (s, target) ← placeCard s payer .permanent pirate
  let s := updateSingleObject s target (·.addCounterVal endurance 1)
  let armed ← runActions s (⟨.player payer, .activateAbility medic 1⟩ :: passBoth)
  let (choosing, _) ← execute armed (harm (some target))
  let .chooseReplacement chooser .prevention options false ::
      .arcaneDamage _ effects _ .readChoice _ :: _ := choosing.pending | none
  let effect ← effects.find? fun effect => match effect.action with
    | .fixedPrevent _ _ => sawbonesFirst
    | .counterPrevent _ _ => !sawbonesFirst
    | _ => false
  let settled ← runActions choosing [⟨.player payer, .pickReplacement (some effect.id)⟩]
  return chooser == payer && options.length == 2 &&
    (settled.characteristics target).any (·.life == some 3) &&
    (settled.obj? target).any (fun object => object.counterCount endurance == (if sawbonesFirst then 1 else 0)) &&
    settled.activeReplacements.isEmpty == sawbonesFirst

#guard counterOrder true == some true
#guard counterOrder false == some true

end FabTest.SawbonesPrevention
