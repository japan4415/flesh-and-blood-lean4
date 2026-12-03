module

import FabCards.OMN
import FabCards.OUT
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.OUT
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.GrantedHitEffectSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def strike : CardDef :=
  { id := ⟨"granted-hit-strike"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack],
      supertypes := [.talent .lightning], keywords := [.stealth], power := some 2 } }

private def plain : CardDef :=
  { strike with id := ⟨"granted-hit-plain"⟩
                front := { strike.front with keywords := [], supertypes := [] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := GameConfig.ccDuel,
    cards := ⟨[strike, plain, OUT.OUT_234, OUT.OUT_235, OUT.OUT_236, OMN.OMN_203] ++ cards⟩,
    active := some payer, turnOrder := [payer, opponent], phase := .actionPhase,
    pending := [.priority payer 0] }
  (((s.setLife payer 60).setLife opponent 60).setPool payer { actionPoints := 5, resources := 30 })

private def applyHitTrigger (s : GameState) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def grantHit (reaction : CardDef) (token : CardId) (recipient : PlayerId) (bonus : Nat) : Option Bool := do
  let (s, card) ← placeInHand (board [reaction]) payer strike
  let (s, spell) ← placeInHand s payer reaction
  let waiting ← runActions s (⟨.player payer, .playCard card⟩ :: (passBoth ++ passBoth))
  let window ← runActions waiting (⟨.player opponent, .defendDone⟩ :: passBoth)
  let granted ← runActions window (⟨.player payer, .playCard spell⟩ :: passBoth)
  let link ← granted.combat.bind CombatChain.activeLink?
  let hit ← runActions granted passBoth
  let rewarded ← applyHitTrigger hit
  return linkAttackPower granted link == 2 + bonus && controlledPermanentCount rewarded recipient token == 1

#guard [(OUT.OUT_021_R, OUT.OUT_234.id), (OUT.OUT_022_R, OUT.OUT_235.id), (OUT.OUT_023_R, OUT.OUT_236.id)].all
  fun (reaction, token) => grantHit reaction token opponent 3 == some true
#guard grantHit OMN.OMN_158_B OMN.OMN_203.id payer 1 == some true

private def wrongAttackRejectsGrant (reaction : CardDef) : Option Bool := do
  let (s, card) ← placeInHand (board [reaction]) payer plain
  let (s, spell) ← placeInHand s payer reaction
  let waiting ← runActions s (⟨.player payer, .playCard card⟩ :: (passBoth ++ passBoth))
  let window ← runActions waiting (⟨.player opponent, .defendDone⟩ :: passBoth)
  return !(canPlayCard window payer spell)

#guard wrongAttackRejectsGrant OUT.OUT_022_R == some true
#guard wrongAttackRejectsGrant OMN.OMN_158_B == some true

private def enterAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (held, id) ← placeInHand s payer card
  runActions held (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def emptyLink (s : GameState) : Option GameState := do
  let defending ← enterAttack s strike
  runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def rupture (links : Nat) : Option Bool := do
  let target := UPR.UPR_093_R
  let (s, _) ← placeCard (board [target, UPR.UPR_098_R]) opponent .arsenal strike
  let ready ← (List.range links).foldlM (fun current _ => emptyLink current) s
  let burst ← enterAttack ready UPR.UPR_098_R
  let link ← burst.combat.bind CombatChain.activeLink?
  let entered ← enterAttack ready target
  let hit ← runActions entered (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let settled ← if links ≥ 3 then applyHitTrigger hit else some hit
  let base := (UPR.UPR_098_R.front.power.getD 0).toNat
  return (settled.zone (.player opponent .arsenal)).isEmpty == (links ≥ 3) &&
    linkAttackPower burst link == base + if links ≥ 3 then 3 else 0

#guard rupture 0 == some true
#guard rupture 3 == some true

private def storm (spell : CardDef) (power : Nat) (goAgain spendFlow : Bool) : Option Bool := do
  let (s, strikeId) ← placeInHand (board [spell]) payer strike
  let (s, instant) ← placeInHand s payer spell
  let s := createTokens (createTokens s payer OMN.OMN_203.id 1) opponent OMN.OMN_203.id 1
  let flow ← (s.zone (.player payer .permanent)).head?
  let rival ← (s.zone (.player opponent .permanent)).head?
  let s := s.setPool payer { actionPoints := 1, resources := if spendFlow then 0 else 1 }
  let opened ← runActions s (⟨.player payer, .playCard strikeId⟩ :: passBoth ++ passBoth)
  let window ← runActions opened (⟨.player opponent, .defendDone⟩ :: passBoth)
  let choose ← runActions window [⟨.player payer, .playCard instant⟩]
  let payment ← runActions choose [⟨.player payer, .pickMay spendFlow⟩]
  let chosen ← if spendFlow then do
      let wrong := Action.mk (.player payer) (.pickObjectTarget rival)
      if (legalActions payment).contains wrong then none else
        runActions payment [⟨.player payer, .pickObjectTarget flow⟩]
    else some payment
  let resolved ← runActions chosen passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return spell.wfBool && linkAttackPower resolved link == power &&
    linkHasKeyword resolved link .goAgain == goAgain &&
    (resolved.poolOf payer).resources == 0 && (resolved.locate flow).isNone == spendFlow &&
    (resolved.locate rival).isSome

#guard [(OMN.OMN_190_R, 5, false), (OMN.OMN_191_Y, 0, false), (OMN.OMN_192_B, 2, true)].all
  fun (spell, power, goAgain) =>
    storm spell power goAgain false == some true && storm spell power goAgain true == some true &&
      wrongAttackRejectsGrant spell == some true

private def livewire (defended : Bool) : Option Bool := do
  let spell := OMN.OMN_159_R
  let block : CardDef := { id := ⟨"livewire-fixture-block"⟩, front := { name := "Fixture block", types := [.block], defense := some 3 } }
  let (s, instant) ← placeInHand (board [spell, block]) payer spell
  let (s, blocker) ← placeInHand s opponent block
  let defending ← enterAttack s strike
  let blockers := if defended then [Action.mk (.player opponent) (.defendCard blocker)] else []
  let window ← runActions defending (blockers ++ [⟨.player opponent, .defendDone⟩] ++ passBoth)
  let granted ← runActions window (⟨.player payer, .playCard instant⟩ :: passBoth)
  let hit ← runActions granted passBoth
  let result ← if defended then some hit else applyHitTrigger hit
  return spell.wfBool && hit.pendingTriggers.length == (if defended then 0 else 1) &&
    result.lifeOf opponent == (if defended then 60 else 54)

#guard livewire false == some true && livewire true == some true
#guard wrongAttackRejectsGrant OMN.OMN_159_R == some true

end FabTest.GrantedHitEffectSimulations
