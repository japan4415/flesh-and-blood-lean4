module

import FabCards.HNT
import FabCards.OMN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.OMN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.DefenderCountAndAxes

open Fab FabCards FabTest.CruSimulationFixtures

private def strike := WTR.WTR_203_R
private def brawler := SUP.SUP_218_R
private def kabuto := HNT.HNT_115
private def buff := OMN.OMN_243_R

private def weapon (subtype : Subtype) (name : String) : CardDef := {
  id := ⟨"fixture-defenders-" ++ name⟩
  front := {
    name, types := [.weapon], subtypes := [subtype, .oneHanded], power := some 3,
    abilities := [WTR.weaponAttackAbility 0] } }

private def armor : CardDef := {
  id := ⟨"fixture-defenders-armor"⟩
  front := { name := "Fixture block", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[strike, brawler, kabuto, buff, armor] ++ cards⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 5 }

private def act (action : ActionKind) : Action := ⟨.player payer, action⟩
private def defend (action : ActionKind) : Action := ⟨.player opponent, action⟩

private def untilResolution (s : GameState) : Nat → Option GameState
  | 0 => none
  | fuel + 1 => do
    if s.combat.any (·.step == .resolution) then some s else
    let action ← (legalActions s).find? (fun a => a.kind == .pass || a.kind == .defendDone)
    let next ← runActions s [action]
    untilResolution next fuel

private def brawl (empty threeBlocks : Bool) : Option Bool := do
  let (s, attacker) ← placeInHand (board []) payer brawler
  let s ← if empty then some s else (placeCard s payer .deck strike).map Prod.fst
  let (s, armorId) ← placeCard s opponent .head armor
  let (s, first) ← placeInHand s opponent strike
  let (s, second) ← placeInHand s opponent strike
  let stacking ← runActions s [act (.playCard attacker)]
  let layer ← (stacking.zone .stack).head?
  let blocking ← runActions stacking (passBoth ++ passBoth)
  let blockers := [armorId, first] ++ (if threeBlocks then [second] else [])
  let defended ← runActions blocking (blockers.map fun id => defend (.defendCard id))
  let link ← defended.combat.bind CombatChain.activeLink?
  let resolved ← untilResolution defended 15
  return brawler.wfBool && objEffectivePower stacking layer == some 6 &&
    linkAttackPower defended link == (if empty then 10 else 6) &&
    linkHasKeyword defended link .goAgain == threeBlocks &&
    (resolved.poolOf payer).actionPoints == (if threeBlocks then 2 else 1)

#guard [false, true].all fun empty => [false, true].all fun three => brawl empty three == some true

private def stopWeapon : Option Bool := do
  let sword := weapon .sword "Sword"
  let (s, gear) ← placeCard (board [sword]) opponent .head kabuto
  let (s, rivalSword) ← placeCard s payer .weapon sword
  let (s, friendlySword) ← placeCard s opponent .weapon sword
  let (s, first) ← placeInHand s payer strike
  let (s, nextAttack) ← placeInHand s payer strike
  let blocking ← runActions s (act (.playCard first) :: passBoth ++ passBoth)
  let defended ← runActions blocking [defend (.defendCard gear), defend .defendDone]
  let locked ← resolveSingleTrigger defended
  let resolved ← untilResolution locked 18
  let friendly := { resolved.setPool opponent { actionPoints := 1 } with active := some opponent, combat := none }
  let (next, _) ← microStep { resolved with pending := [.endTurnFinish] }
  let resumed := { next.setPool payer { actionPoints := 1 } with active := some payer, phase := .actionPhase, combat := none }
  return kabuto.wfBool && canAttackWithWeapon s payer rivalSword &&
    !canAttackWithWeapon resolved payer rivalSword && canPlayCard resolved payer nextAttack &&
    canAttackWithWeapon friendly opponent friendlySword && canAttackWithWeapon resumed payer rivalSword

#guard stopWeapon == some true

private def axeReward : Option Bool := do
  let axe := weapon .axe "Axe"
  let sword := weapon .sword "Sword"
  let (s, axeId) ← placeCard (board [axe, sword]) payer .weapon axe
  let (s, swordId) ← placeCard s payer .weapon sword
  let (s, theirs) ← placeCard s opponent .weapon axe
  let (s, foeHand) ← placeInHand s opponent strike
  let (s, action) ← placeInHand s payer buff
  let granted ← runActions s (act (.playCard action) :: passBoth)
  let (granted, lateAxe) ← placeCard granted payer .weapon axe
  let blocking ← runActions granted (act (.attackWeapon axeId) :: passBoth ++ passBoth)
  let damage ← runActions blocking (defend .defendDone :: passBoth ++ passBoth)
  let cleared ← resolveSingleTrigger damage
  return buff.wfBool && (grantedAttackAbilities granted axeId).length == 1 &&
    [swordId, theirs, lateAxe].all (fun id => (grantedAttackAbilities granted id).isEmpty) &&
    (granted.poolOf payer).actionPoints == 2 &&
    damage.lifeOf opponent == 27 && (damage.zone (.player opponent .hand)).contains foeHand &&
    (cleared.zone (.player opponent .hand)).isEmpty &&
    (cleared.zone (.player opponent .graveyard)).length == 1

#guard axeReward == some true

private def brawlerDefending : Option Bool := do
  let (s, defense) ← placeInHand (board []) opponent brawler
  let (s, attacker) ← placeInHand s payer strike
  let blocking ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  let defended ← runActions blocking [defend (.defendCard defense)]
  let link ← defended.combat.bind CombatChain.activeLink?
  let defender ← link.defending.head?
  return objEffectivePower defended defender == some 6 && linkTotalDefense defended link == 2

#guard brawlerDefending == some true

private def drum : Option Bool := do
  let card := SUP.SUP_219_B
  let had := [HVY.HVY_240, SUP.SUP_239, TCC.TCC_105, SUP.SUP_241]
  let never := TCC.TCC_107
  let (s, played) ← placeInHand (board (card :: never :: had)) payer card
  let effects := (had.map fun token => Effect.prim (.createToken .controller token.id 1)) ++
    [.prim (.createToken .opposingHero never.id 1)]
  let (s, _) ← (advance 64 { s with pending := .run payer played false [] effects :: s.pending } []).toOption
  let gone := s.zone (.player payer .permanent)
  let effects := gone.map (fun id => Effect.prim (.destroy (.declared id)))
  let (s, _) ← (advance 64 { s with pending := .run payer played false [] effects :: s.pending } []).toOption
  let announced ← runActions s [act (.playCard played), act .pass]
  let (finished, events) ← (step 64 announced (defend .pass)).toOption
  let created := events.filterMap fun
    | .tokenCreated _ _ token => some token
    | _ => none
  return card.wfBool && gone.length == 4 && (s.zone (.player payer .permanent)).isEmpty &&
    created == had.map (·.id) && (finished.poolOf payer).actionPoints == 2 &&
    controlledPermanentCount finished payer never.id == 0 &&
    controlledPermanentCount finished opponent never.id == 1

#guard drum == some true

end FabTest.DefenderCountAndAxes
