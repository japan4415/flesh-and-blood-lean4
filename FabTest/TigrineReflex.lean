module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TigrineReflex

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (ninja : Bool) : CardDef := {
  id := ⟨if ninja then "Tigrine Ninja fixture" else "Tigrine generic fixture"⟩
  front := {
    name := if ninja then "Tigrine Ninja fixture" else "Tigrine generic fixture"
    types := [.action], subtypes := [.attack], power := some 3
    supertypes := if ninja then [.class_ .ninja] else []
    cost := some { actionPoints := 1 } } }

private def sword : CardDef := {
  id := ⟨"Tigrine sword fixture"⟩
  front := {
    name := "Tigrine sword fixture", types := [.weapon], subtypes := [.sword, .oneHanded], power := some 3
    supertypes := [.class_ .ninja], abilities := [WTR.weaponAttackAbility 0] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[PEN.PEN_035_R, DYN.DYN_065, strike true, strike false, sword]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def reaction (ninja weapon remove : Bool) : Option Bool := do
  let card := if weapon then sword else strike ninja
  let (s, source) ← placeCard board payer (if weapon then .weapon else .hand) card
  let (s, reflex) ← placeInHand s payer PEN.PEN_035_R
  let attack := if weapon then .attackWeapon source else .playCard source
  let attacking ← runActions s (act attack :: passBoth ++ passBoth)
  let ready ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth)
  let target ← (ready.combat.bind CombatChain.activeLink?).bind (·.attack)
  let play := act (.activateAbility reflex 0 (some target))
  let legal := legalActions ready
  if !ninja then return !legal.contains play
  let (paid, events) ← (step 64 ready play).toOption
  let pending ← if remove then
      (moveObj paid target (.player payer .graveyard) .top false).map Prod.fst
    else some paid
  let finished ← runActions pending passBoth
  let found := (finished.zone (.player payer .hand)).any fun id =>
    (finished.cardDefOf? id).any (·.id == DYN.DYN_065.id)
  return PEN.PEN_035_R.wfBool && legal.contains play && (paid.obj? reflex).isNone &&
    events.contains (.madePublic payer reflex PEN.PEN_035_R.id) && found &&
    (if remove then true else (finished.combat.bind CombatChain.activeLink?).any
      (fun link => linkAttackPower finished link == 4))

#guard reaction false false false == some true
#guard [false, true].all fun withWeapon => [false, true].all fun remove => reaction true withWeapon remove == some true

private def combo (tiger : Bool) : Option Bool := do
  let earlier := if tiger then DYN.DYN_065 else strike true
  let (s, first) ← placeInHand board payer earlier
  let (s, second) ← placeInHand s payer PEN.PEN_035_R
  let attack ← runActions s (act (.playCard first) :: passBoth ++ passBoth)
  let settled ← runActions attack (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let next ← runActions settled (act (.playCard second) :: passBoth ++ passBoth)
  let link ← next.combat.bind CombatChain.activeLink?
  return linkAttackPower next link == (if tiger then 4 else 3) && linkHasKeyword next link .goAgain == tiger

#guard combo true == some true
#guard combo false == some true

end FabTest.TigrineReflex
