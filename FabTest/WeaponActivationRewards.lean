module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.WeaponActivationRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def ping : Ability :=
  .activated .instant false {} [] none false { body := .nop }

private def weapon : CardDef := {
  id := ⟨"Spellbane weapon fixture"⟩
  front := { name := "Spellbane weapon fixture", types := [.weapon], subtypes := [.sword], abilities := [ping] } }

private def bow : CardDef := {
  id := ⟨"Shark Harpoon bow fixture"⟩
  front := { name := "Shark Harpoon bow fixture", types := [.weapon], subtypes := [.bow] } }

private def cannon : CardDef := {
  id := ⟨"Shark Harpoon cannon fixture"⟩
  front := { name := "Shark Harpoon cannon fixture", types := [.action], subtypes := [.item, .cannon], abilities := [ping] } }

private def stock : CardDef := {
  id := ⟨"Shark Harpoon arsenal fixture"⟩
  front := { name := "Shark Harpoon arsenal fixture", types := [.action], defense := some 3 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[PEN.PEN_043, PEN.PEN_166_Y, weapon, bow, cannon, stock, DYN.DYN_243]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def spellbane (activated : Bool) : Option Bool := do
  let (s, head) ← placeCard board payer .head PEN.PEN_043
  let (s, sword) ← placeCard s payer .weapon weapon
  let stack ← runActions s [act (.activateAbility head 0)]
  let stacked ← if activated then runActions stack (act (.activateAbility sword 0) :: passBoth) else some stack
  let shielded ← runActions stacked passBoth
  let (other, _) := applyDamageWithPrevention shielded payer .physical 1
  let (first, _) := applyDamageWithPrevention other payer .arcane 1
  let (next, _) := applyDamageWithPrevention first payer .arcane 2
  return PEN.PEN_043.wfBool && shielded.weaponActivatedThisTurn.contains payer == activated &&
    (shielded.obj? head).isNone && other.lifeOf payer == 29 && first.lifeOf payer == 29 &&
    next.lifeOf payer == (if activated then 28 else 27)

#guard spellbane false == some true
#guard spellbane true == some true

private def harpoon (activated arsenal : Bool) : Option Bool := do
  let (s, _) ← placeCard board payer .weapon bow
  let (s, item) ← placeCard s payer .permanent cannon
  let (s, arrow) ← placeCard s payer .arsenal PEN.PEN_166_Y
  let (s, stockId) ← if arsenal then placeCard s opponent .arsenal stock else some (s, ⟨100⟩)
  let s := updateSingleObject s stockId fun object => { object with faceDown := true }
  let defending ← runActions s (act (.playCard arrow) :: passBoth ++ passBoth)
  let reaction ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let loaded ← if activated then runActions reaction (act (.activateAbility item 0) :: passBoth) else some reaction
  let hit ← runActions loaded passBoth
  let resolved ← if activated then resolveSingleTrigger hit else some hit
  let gold := controlledPermanentCount resolved payer DYN.DYN_243.id
  return PEN.PEN_166_Y.wfBool && hit.pendingTriggers.length == (if activated then 1 else 0) &&
    (resolved.locate stockId).isSome == (arsenal && !activated) &&
    gold == (if arsenal && activated then 1 else 0)

#guard [false, true].all fun activated => [false, true].all fun arsenal => harpoon activated arsenal == some true

end FabTest.WeaponActivationRewards
