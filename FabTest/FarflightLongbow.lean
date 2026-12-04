module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.FarflightLongbow

open Fab FabCards FabTest.CruSimulationFixtures

private def bow := PEN.PEN_078
private def far : PlayerId := ⟨2⟩
private def left : PlayerId := ⟨3⟩

private def arrow : CardDef := {
  id := ⟨"Farflight Arrow fixture"⟩
  front := {
    name := "Fixture Arrow", types := [.action], subtypes := [.attack, .arrow],
    power := some 3, cost := some { actionPoints := 1 } } }

private def ally : CardDef := {
  id := ⟨"Farflight Ally fixture"⟩
  front := { name := "Fixture Ally", types := [.action], subtypes := [.ally], life := some 8 } }

private def sentinel : CardDef := MON.MON_005_Y

private def board : GameState :=
  let s : GameState := {
    config := { format := .upf, mode := .upf 4, ruleSet := .coreOnly },
    cards := ⟨[bow, arrow, ally, sentinel]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent, far, left],
    pending := [.priority payer 0] }
  (s.turnOrder.foldl (fun board hero => board.setLife hero 20) s).setPool payer
    { actionPoints := 1, resources := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def passes : List Action := board.turnOrder.map (fun player => ⟨.player player, .pass⟩)

private def target (useAlly : Bool) : Option Bool := do
  let (s, steed) ← placeCard board far .permanent ally
  let (s, held) ← placeInHand s payer arrow
  let basic := attackRecipientChoices s payer (some held)
  let (s, weapon) ← placeCard s payer .weapon bow
  let offered ← runActions s (act (.activateAbility weapon 0) :: passes)
  let loaded ← runActions offered [act (.pickShuffleCard (some held)), act (.pickShuffleCard none)]
  let [projectile] := loaded.zone (.player payer .arsenal) | none
  let announced ← runActions loaded [act (.playCard projectile)]
  let .chooseAttackRecipient _ _ choices :: _ := announced.pending | none
  let recipient := if useAlly then AttackTarget.ally steed else .hero far
  let entered ← runActions announced (act recipient.selection :: passes)
  let attack ← entered.combat.bind CombatChain.activeLink?
  return bow.wfBool && (loaded.obj? weapon).any (·.tapped) && (loaded.obj? projectile).any (!·.faceDown) &&
    (loaded.poolOf payer).resources == 0 && !(basic.contains (.hero far)) && !(basic.contains (.ally steed)) &&
    choices.contains (.hero far) && choices.contains (.ally steed) && attack.attackRecipient == some recipient &&
    attack.defender == far && validAttackRecipient entered payer recipient attack.attack

private def compulsory : Option Bool := do
  let (s, _) ← placeCard board payer .weapon bow
  let (s, must) ← placeCard s opponent .permanent sentinel
  let (s, card) ← placeCard s payer .arsenal arrow
  return attackRecipientChoices s payer (some card) == [.spectra must]

#guard target true == some true
#guard target false == some true
#guard compulsory == some true

end FabTest.FarflightLongbow
