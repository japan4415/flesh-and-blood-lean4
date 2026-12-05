module

import FabTest.EleFusionFixtures
import FabCards.ELE
meta import FabTest.EleFusionFixtures
meta import FabCards.ELE

/-! # Tales of Aria extra bow activations and timing -/

namespace FabTest.EleRangerBowTimingSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 2 }

-- ELE041–ELE043 allow an additional instant-speed use of the bow. An
-- action-speed bow's own use still requires action timing.
private def bowTiming (arrow : CardDef) (baseAction usedFirst fused : Bool) : Option Bool := do
  let power ← arrow.front.power
  let speed := if baseAction then ActivationSpeed.action else .instant
  let normal : Ability :=
    .activated speed true { resources := 1, actionPoints := if baseAction then 1 else 0 } [] none false
      { body := .nop }
  let bow : CardDef :=
    { id := ⟨"simulation-bow-with-additional-instant-use"⟩
      front := { name := "Test bow with normal activation", types := [.weapon], subtypes := [.bow, .twoHanded],
                 abilities := [normal, normal] } }
  let revealCard : CardDef :=
    { id := ⟨"simulation-extra-bow-use-material"⟩
      front := { name := "Test Lightning material", types := [.action], supertypes := [.talent .lightning] } }
  let (armed, source) ← placeCard (board [bow, arrow, revealCard]) payer .weapon bow
  let (loaded, projectile) ← placeCard armed payer .arsenal arrow
  let (ready, proof) ← placeInHand loaded payer revealCard
  let original : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let extra : Action := ⟨.player payer, .activateAbility source 2 none⟩
  let otherExtra : Action := ⟨.player payer, .activateAbility source 3 none⟩
  let prepared ← if usedFirst then runActions ready (original :: passBoth) else some ready
  let (paid, _) ← playSingleFusion prepared payer projectile proof fused
  let layer ← (paid.zone .stack).head?
  let fusePaid := (paid.layerMeta.get? layer.n).any (·.additionalCostPaid)
  let attacking ← runActions paid passBoth
  let [trigger] ← some attacking.pendingTriggers | none
  let stacked ← runActions attacking [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let enabled ← runActions stacked passBoth
  let withExtra ← if fused then runActions enabled (extra :: passBoth) else some enabled
  let withBoth ← if fused then runActions withExtra (otherExtra :: passBoth) else some withExtra
  let defending ← runActions withBoth passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let finished ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let freshPriority := { finished with combat := none, pending := [.priority payer 0] }
  let afterNormal ← if usedFirst then some freshPriority else runActions freshPriority (original :: passBoth)
  let (afterCleanup, _) ← (advance 64 { afterNormal with pending := [.endTurnCleanup payer] } []).toOption
  let tomorrow := ({ afterCleanup with turn := afterCleanup.turn + 1, pending := [.priority payer 0] }).setPool
    payer { resources := 1, actionPoints := 1 }
  return fusePaid == fused && !(legalActions paid).contains extra &&
    !(legalActions stacked).contains extra &&
    (legalActions enabled).contains original == (!baseAction && !usedFirst) &&
    (legalActions enabled).contains extra == fused && !(legalActions withExtra).contains extra &&
    (legalActions withExtra).contains otherExtra == fused && !(legalActions withBoth).contains otherExtra &&
    (withBoth.poolOf payer).actionPoints == (enabled.poolOf payer).actionPoints &&
    linkAttackPower defending link == power && finished.lifeOf opponent == 30 - power &&
    (legalActions freshPriority).contains original == !usedFirst &&
    !(legalActions afterNormal).contains original && !(legalActions afterNormal).contains extra &&
    (afterNormal.poolOf payer).resources == (if fused then 0 else 2) &&
    afterCleanup.extraBowActivationsUsed.isEmpty &&
    (legalActions tomorrow).contains original && !(legalActions tomorrow).contains extra

#guard [FabCards.ELE.ELE_041_R, FabCards.ELE.ELE_042_Y, FabCards.ELE.ELE_043_B].all fun card =>
  [true, false].all fun baseAction =>
  [true, false].all fun usedFirst => [true, false].all fun fused =>
    bowTiming card baseAction usedFirst fused == some true

end FabTest.EleRangerBowTimingSimulations
