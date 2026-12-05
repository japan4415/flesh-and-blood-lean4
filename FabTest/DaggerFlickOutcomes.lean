module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.DaggerFlickOutcomes

open Fab FabCards FabTest.CruSimulationFixtures

private def dagger : CardDef :=
  { id := ⟨"Dagger flick outcome fixture"⟩
    front := {
      name := "Dagger flick outcome fixture", types := [.weapon], subtypes := [.dagger, .oneHanded]
      power := some 2, abilities := [WTR.weaponAttackAbility 0] } }

private def filler : CardDef :=
  { id := ⟨"Dagger flick draw fixture"⟩
    front := { name := "Dagger flick draw fixture", types := [.action] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨dagger :: cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 4, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def openReaction (s : GameState) (blade : ObjId) : Option GameState := do
  let opened ← runActions s (act (.attackWeapon blade) :: passBoth ++ passBoth)
  runActions opened (defAct .defendDone :: passBoth)

private def danger : Option Bool := do
  let card := HNT.HNT_173
  let (s, gear) ← placeCard (board [card]) payer .arms card
  let (s, blade) ← placeCard s payer .weapon dagger
  let (s, thrower) ← placeCard s payer .weapon dagger
  let (s, foreign) ← placeCard s opponent .weapon dagger
  let reacting ← openReaction s blade
  let activate (target : ObjId) := act (.activateAbility gear 0 (some target))
  let picks := legalActions reacting
  let stacked ← runActions reacting [activate thrower]
  let done ← runActions stacked passBoth
  return card.wfBool && picks.contains (activate thrower) &&
    !(picks.contains (activate blade)) && !(picks.contains (activate foreign)) &&
    stacked.locate gear == none && done.locate thrower == none &&
    done.locate blade == some .combatChain &&
    done.lifeOf opponent == 39 && done.weaponHitsThisTurn.contains thrower

#guard danger == some true

private def pain (withDagger : Bool) : Option Bool := do
  let card := HNT.HNT_174_R
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, blade) ← if withDagger then placeCard s payer .weapon dagger else some (s, ⟨0⟩)
  let (s, foreign) ← placeCard s opponent .weapon dagger
  let opened ← runActions s (act (.playCard source) :: passBoth ++ passBoth)
  let hit ← runActions opened (defAct .defendDone :: passBoth ++ passBoth)
  if !withDagger then
    return hit.lifeOf opponent == 37 && !hit.pendingTriggers.any fun trigger =>
      !(trigger.targetDeclarations hit).isEmpty
  else
    let [trigger] := hit.pendingTriggers | none
    let declared ← runActions hit [act (.pickTriggerStart payer)]
    let choose (id : ObjId) := act (.pickTrigger trigger.id none (some id))
    let done ← runActions declared (choose blade :: passBoth)
    return card.wfBool && (legalActions declared).contains (choose blade) &&
      !(legalActions declared).contains (choose foreign) && done.lifeOf opponent == 36 &&
      done.locate blade == some (.player payer .weapon) && done.weaponHitsThisTurn.contains blade

#guard [false, true].all fun equipped => pain equipped == some true

private def throwDagger (shields : Nat) : Option Bool := do
  let card := HNT.HNT_175_B
  let (s, reaction) ← placeInHand (board [card, filler]) payer card
  let (s, blade) ← placeCard s payer .weapon dagger
  let (s, chosen) ← placeCard s payer .weapon dagger
  let (s, foreign) ← placeCard s opponent .weapon dagger
  let (s, _) ← placeCard s payer .deck filler
  let reacting ← openReaction s blade
  let fixed (id : Nat) : ReplacementEffect := {
    id, source := foreign, controller := opponent, stage := .prevention, action := .fixedPrevent 1 }
  let withPrevention := { reacting with
    activeReplacements := (List.range shields).map (fun n => fixed (80 + n)) }
  let selecting ← runActions withPrevention [act (.playCard reaction)]
  let choices := legalActions selecting
  let resolved ← runActions selecting (act (.pickWeaponTarget chosen) :: passBoth)
  let done ← if 1 < shields then runActions resolved [defAct (.pickReplacement (some 80))] else some resolved
  let hit := shields == 0
  let drawn := (done.zone (.player payer .hand)).any fun id => (done.cardDefOf? id).any (·.id == filler.id)
  return card.wfBool && choices.contains (act (.pickWeaponTarget chosen)) &&
    !(choices.contains (act (.pickWeaponTarget blade))) && !(choices.contains (act (.pickWeaponTarget foreign))) &&
    (done.locate chosen).isNone && done.locate blade == some .combatChain &&
    done.lifeOf opponent == (if hit then 39 else 40) &&
    drawn == hit && done.weaponHitsThisTurn.contains chosen == hit

#guard [0, 1, 2].all fun shields => throwDagger shields == some true

end FabTest.DaggerFlickOutcomes
