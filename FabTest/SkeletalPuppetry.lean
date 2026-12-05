module

import FabCards.IAR
import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.SkeletalPuppetry

open Fab FabCards FabTest.CruSimulationFixtures

private def ally : CardDef := {
  id := ⟨"Skeletal Puppetry fixture Ally"⟩
  front := {
    name := "Ally", types := [.action], subtypes := [.ally], power := some 2, life := some 2
    abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .allyAttack }] } }

private def other : CardDef := {
  id := ⟨"Skeletal Puppetry fixture Other"⟩
  front := { name := "Non-Ally", types := [.action], cost := some { actionPoints := 1 }, pitch := some 2 } }

private def board (puppetry : CardDef) (resources : Nat) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[puppetry, ally, other, ELE.ELE_111]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def payAndAttack (puppetry : CardDef) (power : Nat) (alternative taxed : Bool) : Option Bool := do
  let (s, source) ← placeCard (board puppetry (if alternative then 0 else 2)) payer .permanent ally
  let (s, discarded) ← placeInHand s payer ally
  let (s, pitch) ← placeInHand s payer other
  let s := if taxed then createTokens s payer ELE.ELE_111.id 1 else s
  let (s, play) ← placeInHand s payer puppetry
  let choosing ← runActions s [act (.playCard play)]
  let .chooseOptionalPlayCost _ _ _ _ _ (.discardInsteadOfResources adjusted _) :: _ := choosing.pending | none
  let paid ← runActions choosing
    ([act (.pickMay alternative)] ++ if taxed then [act (.pitchCard pitch)] else [])
  let validDiscard := (legalActions paid).contains (act (.pickHandCostCard discarded)) &&
    !(legalActions paid).contains (act (.pickHandCostCard pitch))
  let settledCost ← runActions paid (if alternative then [act (.pickHandCostCard discarded)] else [])
  let afterTax ← if taxed then resolveSingleTrigger settledCost else some settledCost
  let resolved ← runActions afterTax passBoth
  let attacking ← runActions resolved ([act (.activateAbility source 0)] ++ passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return puppetry.wfBool && adjusted.resources == (if taxed then 1 else 0) &&
    validDiscard == alternative && (resolved.locate discarded).isNone == alternative &&
    link.attackSource == some source && linkAttackPower attacking link == 2 + power &&
    linkHasKeyword attacking link .goAgain &&
    !attacking.activeEffects.any (fun effect => effect.target == .nextAttack { subtypes := [.ally] })

private def triggeredAttack : Option Bool := do
  let puppetry := IAR.IAR_096_B
  let (s, source) ← placeCard (board puppetry 2) payer .permanent ally
  let (s, play) ← placeInHand s payer puppetry
  let resolved ← runActions s (act (.playCard play) :: passBoth)
  let (stacked, proxy) ← addObject resolved .stack {
    kind := .attackProxy source (some (captureLki resolved source payer))
    owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let record : LayerInfo := { controller := payer, attackRecipient := some (.hero opponent) }
  let (started, _) ← (advance 64 {
    stacked with layerMeta := stacked.layerMeta.insert proxy.n record, pending := [.resolveStack] } []).toOption
  let link ← started.combat.bind CombatChain.activeLink?
  return link.attackSource == some source && linkAttackPower started link == 3 &&
    linkHasKeyword started link .goAgain

#guard payAndAttack IAR.IAR_094_R 3 true false == some true
#guard payAndAttack IAR.IAR_095_Y 2 false false == some true
#guard payAndAttack IAR.IAR_096_B 1 true true == some true
#guard triggeredAttack == some true

end FabTest.SkeletalPuppetry
