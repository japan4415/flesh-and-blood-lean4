module

import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.LifeOfTheParty

open Fab FabCards FabTest.CruSimulationFixtures

private def brew := WTR.WTR_162_B

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (party : CardDef) (resources : Nat) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[party, brew]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 1 }

private def hitReward (link : ChainLink) : Bool :=
  link.grantedAbilities.any fun
    | .triggered .onHit _ _ _ { body := .prim (.gainLife .controller (.const 2)), .. } => true
    | _ => false

private def alternative (party : CardDef) (destroy tax : Bool) : Option Bool := do
  let s := board party (if tax then 1 else 0)
  let surcharge : ContinuousEffect := {
    id := 0, source := ⟨0⟩, controller := payer, target := .cardPlaysBy payer
    op := .addCostRes 1, timestamp := ⟨0⟩ }
  let s := if tax then { s with activeEffects := [surcharge], nextTimestamp := 1 } else s
  let (s, held) ← placeInHand s payer party
  let (s, inHand) ← placeInHand s payer brew
  let (s, installed) ← placeCard s payer .permanent brew
  let choosing ← runActions s [act (.playCard held)]
  let .chooseOptionalPlayCost _ _ _ _ _ (.permanentsInsteadOfResources adjusted _ _ _ (some _)) :: _ :=
    choosing.pending | none
  let payment := if destroy then [act (.pickMay true), act (.pickObjectTarget installed)] else
    [act (.pickMay false), act (.pickMay true), act (.pickHandCostCard inHand)]
  let paid ← runActions choosing payment
  let settled ← resolveSingleTrigger paid
  let attack ← runActions settled (passBoth ++ passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return party.wfBool && adjusted.resources == (if tax then 1 else 0) &&
    (attack.locate installed).isNone == destroy && (attack.locate inHand).isNone == !destroy &&
    linkAttackPower attack link == (party.front.power.getD 0).toNat + 2 &&
    linkHasKeyword attack link .goAgain && hitReward link

private def randomMode (index : Nat) : Option Bool := do
  let party := EVR.EVR_163_B
  let (s, held) ← placeInHand (board party 2) payer party
  let paid ← runActions s [act (.playCard held)]
  let waiting ← resolveSingleTrigger paid
  let .chanceEffect _ _ _ _ modes :: _ := waiting.pending | none
  let chosen ← runActions waiting [⟨.chance, .pickMode index⟩]
  let attack ← runActions chosen (passBoth ++ passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return modes.length == 3 && hitReward link == (index == 0) &&
    linkAttackPower attack link == (if index == 1 then 4 else 2) &&
    linkHasKeyword attack link .goAgain == (index == 2)

#guard alternative EVR.EVR_161_R true false == some true
#guard alternative EVR.EVR_162_Y false true == some true
#guard [0, 1, 2].all (fun index => randomMode index == some true)

end FabTest.LifeOfTheParty
