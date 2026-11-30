module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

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
private def bowTiming (power : Int) (baseAction usedFirst fused : Bool) : Option Bool := do
  let speed := if baseAction then ActivationSpeed.action else .instant
  let normal : Ability := .activated speed true { resources := 1 } [] none baseAction { body := .nop }
  let added : Ability := .activated .instant true { resources := 1 } [] none baseAction { body := .nop }
  let bow : CardDef :=
    { id := ⟨"simulation-bow-with-additional-instant-use"⟩
      front := { name := "Test bow with normal activation", types := [.weapon], subtypes := [.bow, .twoHanded],
                 abilities := [normal] } }
  let together := { bow with front := { bow.front with abilities := [normal, added] } }
  let arrow : CardDef :=
    { id := ⟨"simulation-arrow-unlocking-bow-use"⟩
      front := { name := "Test arrow granting another activation", types := [.action], subtypes := [.arrow, .attack],
                 cost := some { actionPoints := 1 }, power := some power, defense := some 3 } }
  let revealCard : CardDef :=
    { id := ⟨"simulation-extra-bow-use-material"⟩
      front := { name := "Test Lightning material", types := [.action], supertypes := [.talent .lightning] } }
  let (armed, source) ← placeCard (board [bow, arrow, revealCard]) payer .weapon bow
  let (loaded, projectile) ← placeCard armed payer .arsenal arrow
  let (ready, proof) ← placeInHand loaded payer revealCard
  let original : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let extra : Action := ⟨.player payer, .activateAbility source 1 none⟩
  let prepared ← if usedFirst then runActions ready (original :: passBoth) else some ready
  let (paid, _) ← playWithFusion prepared payer projectile [.talent .lightning] true (if fused then [proof] else [])
  let layer ← (paid.zone .stack).head?
  let fusePaid := (paid.layerMeta.get? layer.n).any (·.additionalCostPaid)
  let attacking ← runActions paid passBoth
  let enabled := if fusePaid then { attacking with cards := ⟨[together, arrow, revealCard]⟩ } else attacking
  let withExtra ← if fused then runActions enabled (extra :: passBoth) else some enabled
  let defending ← runActions withExtra passBoth
  let link ← defending.combat.bind CombatChain.activeLink?
  let finished ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  let freshPriority := { finished with combat := none, pending := [.priority payer 0] }
  let afterNormal ← if usedFirst then some freshPriority else runActions freshPriority (original :: passBoth)
  let tomorrow := { afterNormal with
    cards := ready.cards, activatedThisTurn := [], turn := afterNormal.turn + 1 }
  return fusePaid == fused && !(legalActions paid).contains extra &&
    (legalActions enabled).contains original == (!baseAction && !usedFirst) &&
    (legalActions enabled).contains extra == fused && !(legalActions withExtra).contains extra &&
    linkAttackPower defending link == power && finished.lifeOf opponent == 30 - power &&
    (legalActions freshPriority).contains original == !usedFirst &&
    !(legalActions afterNormal).contains original && !(legalActions afterNormal).contains extra &&
    (afterNormal.poolOf payer).resources == (if fused then 1 else 2) &&
    (legalActions tomorrow).contains original && !(legalActions tomorrow).contains extra

#guard [4, 3, 2].all fun power => [true, false].all fun baseAction =>
  [true, false].all fun usedFirst => [true, false].all fun fused =>
    bowTiming power baseAction usedFirst fused == some true

end FabTest.EleRangerBowTimingSimulations
