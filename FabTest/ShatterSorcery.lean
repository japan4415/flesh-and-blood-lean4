module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShatterSorcery

open Fab FabCards FabTest.CruSimulationFixtures

private def spell := PEN.PEN_330_B

private def permanent (name : String) (subtype : Subtype) : CardDef := {
  id := ⟨name⟩, front := { name, types := [.action], subtypes := [subtype] } }

private def sigil := permanent "Fixture Sigil of Mist" .aura
private def wrongName := permanent "Fixture Sigilbound Wisp" .aura
private def wrongType := permanent "Fixture Sigil Item" .item

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[spell, sigil, wrongName, wrongType]⟩, active := some payer
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 30).setLife opponent 30

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def target (id : ObjId) : Action := act (.pickObjectTarget id)

private def both (remove : Bool) : Option Bool := do
  let (s, source) ← placeInHand board payer spell
  let (s, chosen) ← placeCard s opponent .permanent sigil
  let (s, nameDecoy) ← placeCard s opponent .permanent wrongName
  let (s, typeDecoy) ← placeCard s opponent .permanent wrongType
  let selecting ← runActions s [act (.playCard source), act (.pickMode 2)]
  let entity ← runActions selecting [target chosen]
  let ready ← runActions entity [act (.pickHeroTarget opponent)]
  let before := if remove then (destroyObject ready chosen).1 else ready
  let finished ← runActions before passBoth
  let (physical, _) := applyDamageWithPrevention finished opponent .physical 2
  let (arcane, _) := applyDamageWithPrevention physical opponent .arcane 2
  let (later, _) := applyDamageWithPrevention arcane opponent .arcane 2
  return spell.wfBool && !(legalActions selecting).contains (target nameDecoy) &&
    !(legalActions selecting).contains (target typeDecoy) &&
    (finished.locate chosen).isNone && (finished.locate nameDecoy).isSome &&
    physical.lifeOf opponent == 28 && arcane.lifeOf opponent == 27 && later.lifeOf opponent == 25 &&
    later.lifeOf payer == 30

private def onlyHeroAvailable : Option Bool := do
  let (s, source) ← placeInHand board payer spell
  let selecting ← runActions s [act (.playCard source)]
  let actions := legalActions selecting
  let finished ← runActions selecting ([act (.pickMode 1), act (.pickHeroTarget payer)] ++ passBoth)
  let (damaged, _) := applyDamageWithPrevention finished payer .arcane 1
  return !(actions.contains (act (.pickMode 0))) && actions.contains (act (.pickMode 1)) &&
    !(actions.contains (act (.pickMode 2))) && damaged.lifeOf payer == 30

#guard both false == some true
#guard both true == some true
#guard onlyHeroAvailable == some true

end FabTest.ShatterSorcery
