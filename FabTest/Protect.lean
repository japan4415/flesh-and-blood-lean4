module

import Fab.Rules.Setup
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import Fab.Rules.Setup
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.Protect

open Fab FabCards.TCC FabTest.CruSimulationFixtures

private def protector : PlayerId := ⟨2⟩
private def otherProtector : PlayerId := ⟨3⟩
private def seats : List PlayerId := [payer, opponent, protector, otherProtector]
private def passes : List Action := seats.map fun player => ⟨.player player, .pass⟩
private def attack (dominate : Bool) : CardDef :=
  { id := ⟨"Protect fixture strike"⟩
    front :=
      { name := "Strike", types := [.action], subtypes := [.attack]
        cost := some { actionPoints := 1 }, power := some 9, defense := some 2
        keywords := if dominate then [.dominate] else [] } }

private def protect (dominate : Bool) : Option Bool := do
  let strike := attack dominate
  let board : GameState :=
    { config := { format := .upf, mode := .upf 4 }
      cards := ⟨[TCC_027, TCC_029, TCC_048_B, TCC_105, strike]⟩
      pending := [.priority payer 0], phase := .actionPhase
      turnOrder := seats, turn := 4, active := some payer }
  let ready := (seats.foldl (fun s p => s.setLife p 20) board).setPool payer { actionPoints := 1 }
  let (s, attackCard) ← placeInHand ready payer strike
  let (s, defender) ← placeInHand s opponent strike
  let (s, _) ← placeCard s protector .hero TCC_027
  let (s, _) ← placeCard s otherProtector .hero TCC_027
  let (s, chivalry) ← placeInHand s protector TCC_048_B
  let (s, unrelated) ← placeInHand s protector strike
  let (s, bastion) ← placeCard s otherProtector .weapon TCC_029
  let defending ← runActions s ([⟨.player payer, .playCard attackCard⟩, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passes ++ passes)
  let handProtect : Action := ⟨.player protector, .defendCard chivalry⟩
  let normal : Action := ⟨.player opponent, .defendCard defender⟩
  let first ← runActions defending [normal, ⟨.player opponent, .defendDone⟩]
  let firstDone ← runActions first ((if dominate then [] else [handProtect]) ++ [⟨.player protector, .defendDone⟩])
  let equipmentProtect : Action := ⟨.player otherProtector, .defendCard bastion⟩
  let finished ← runActions firstDone [equipmentProtect, ⟨.player otherProtector, .defendDone⟩]
  let link ← finished.combat.bind CombatChain.activeLink?
  let rewards := finished.pendingTriggers.map (·.controller)
  return !(legalActions defending).contains handProtect &&
    (legalActions first).contains handProtect == !dominate &&
    !(legalActions first).contains ⟨.player protector, .defendCard unrelated⟩ &&
    !(legalActions first).contains equipmentProtect && firstDone.pendingTriggers.isEmpty &&
    (legalActions firstDone).contains equipmentProtect &&
    rewards.length == (if dominate then 1 else 2) && rewards.contains otherProtector &&
    rewards.contains protector == !dominate &&
    linkTotalDefense finished link == (if dominate then 4 else 7)

#guard protect false == some true
#guard protect true == some true

private def eligibleCopies : Bool :=
  let otherHero := { TCC_027 with
    id := ⟨"Other Guardian Hero"⟩, front := { TCC_027.front with abilities := [] } }
  let db : CardDB := ⟨[TCC_027, TCC_048_B, otherHero]⟩
  let chivalry := List.replicate 4 TCC_048_B.id
  let config : GameConfig := { format := .upf, mode := .upf 4 }
  deckLegalForConfig config db ⟨TCC_027.id, chivalry⟩ &&
    !deckLegalForConfig config db ⟨otherHero.id, chivalry⟩

#guard eligibleCopies

end FabTest.Protect
