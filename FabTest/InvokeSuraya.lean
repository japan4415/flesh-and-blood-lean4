module

import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.InvokeSuraya

open Fab FabCards FabTest.CruSimulationFixtures

private def invocation := DYN.DYN_212_Y
private def shield := MON.MON_104

private def hero : CardDef :=
  { id := ⟨"suraya-fixture-hero"⟩
    front := { name := "Suraya fixture hero", types := [.hero], life := some 20 } }

private def soulCard (light : Bool) : CardDef :=
  let name := if light then "Suraya Light fixture" else "Suraya neutral fixture"
  { id := ⟨name⟩
    front := { name, types := [.action], supertypes := if light then [.talent .light] else [] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[invocation, shield, hero, soulCard true, soulCard false]⟩,
    active := some payer, turn := 4, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 4, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def arena := Zone.player payer .permanent
private def soul := Zone.player payer .soul

private def revealAlly (removed : Bool) : Option Bool := do
  let (s, id) ← placeInHand board payer invocation
  let initial := createTokens (createTokens s payer shield.id 1) opponent shield.id 1
  let [material] := initial.zone arena | none
  let [rival] := initial.zone (.player opponent .permanent) | none
  let waiting ← runActions initial [act (.playCard id)]
  let declared ← runActions waiting [act (.pickObjectTarget material)]
  let ready := if removed then (destroyObject declared material).1 else declared
  let settled ← runActions ready passBoth
  let ally := (settled.zone arena).head?
  return invocation.wfBool && invocation.isLegendary &&
    !(legalActions s).contains (act (.playCard id)) &&
    !(legalActions waiting).contains (act (.pickObjectTarget rival)) &&
    (settled.locate material).isNone &&
    (settled.poolOf payer).actionPoints == 1 &&
    ally.any (fun id => (settled.obj? id).any (fun object =>
        object.faceState == .back && object.tokenMaterials.contains shield.id == !removed) &&
      (livingPermanent? settled id).any (fun (_, life) => life == 4))

#guard [true, false].all fun removed => revealAlly removed == some true

private def attack (accept : Bool) : Option Bool := do
  let (s, spell) ← placeInHand board payer invocation
  let (s, rival) ← placeCard s opponent .hero hero
  let (s, light) ← placeCard s payer .soul (soulCard true)
  let (s, neutral) ← placeCard s payer .soul (soulCard false)
  let ready := createTokens s payer shield.id 1
  let [material] := ready.zone arena | none
  let arrived ← runActions ready ([act (.playCard spell), act (.pickObjectTarget material)] ++ passBoth)
  let [ally] := arrived.zone arena | none
  let declared ← runActions arrived (act (.activateAbility ally 0) :: passBoth)
  let [trigger] := declared.pendingTriggers | none
  let choosing ← runActions declared ([act (.pickTriggerStart payer),
    act (.pickTrigger trigger.id none (some rival))] ++ passBoth)
  let selection := if accept then [act (.pickShuffleCard (some light)), act (.pickShuffleCard none)]
    else [act (.pickShuffleCard none)]
  let paid ← runActions choosing selection
  let afterArcane ← if accept then resolveSingleTrigger paid else some paid
  let defend ← runActions afterArcane passBoth
  let damage ← runActions defend (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let settled ← resolveSingleTrigger damage
  let arcane := if accept then 1 else 0
  return !(legalActions choosing).contains (act (.pickShuffleCard (some neutral))) &&
    (settled.locate light == some soul) == !accept && settled.locate neutral == some soul &&
    afterArcane.lifeOf opponent == 20 - arcane && afterArcane.lifeOf payer == 20 + arcane &&
    settled.lifeOf opponent == 16 - arcane && settled.lifeOf payer == 24 + arcane

#guard [true, false].all fun accept => attack accept == some true

end FabTest.InvokeSuraya
