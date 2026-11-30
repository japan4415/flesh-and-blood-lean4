module

import FabCards.IAR
import FabCards.DYN
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.DYN
meta import FabTest.CruSimulationFixtures

namespace FabTest.UsurpSimulations

open Fab FabTest.CruSimulationFixtures

private def rune := FabCards.ARC.runechantToken
private def gold := FabCards.DYN.DYN_243

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, rune, gold]⟩, active := some payer, turn := 4
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def ownTokens (s : GameState) (p : PlayerId) (card : CardDef) : List ObjId :=
  (s.zone (.player p .permanent)).filter fun id => (s.cardDefOf? id).any (·.id == card.id)

private def pay (card : CardDef) (runes : Nat) (zone : ZoneKind := .hand) : Option Bool := do
  let s := createTokens (createTokens (createTokens (board card) payer rune.id runes)
    opponent rune.id 1) payer gold.id 1
  let own := ownTokens s payer rune
  let (s, id) ← placeCard s payer zone card
  let opposing := ownTokens s opponent rune
  let (announced, initialEvents) ← (step 64 s ⟨.player payer, .playCard id⟩).toOption
  let selected := own.getLast?
  let (paid, events) ← if runes < 2 then some (announced, initialEvents) else do
    let .chooseModal player _ _ _ choices _ :: _ := announced.pending | none
    let id ← selected
    let index ← choices.findIdx? fun effect => effect == .prim (.payUsurp id)
    if player == payer && choices.length == runes && ownTokens announced payer rune == own then
      (step 64 announced ⟨.player payer, .pickMode index⟩).toOption
    else none
  let [layer] ← some (paid.zone .stack) | none
  let info ← paid.layerMeta.get? layer.n
  let spent := (card.front.cost.map (·.resources)).getD 0
  return info.attackPowerBonus == (if runes == 0 then 0 else 2) &&
    ownTokens paid payer rune == own.filter (fun id => selected != some id) &&
    ownTokens paid opponent rune == opposing && (ownTokens paid payer gold).length == 1 &&
    selected.all (fun id => events.contains (.usurped payer layer id)) &&
    (paid.poolOf payer).resources == 10 - spent && (paid.poolOf payer).actionPoints == 0

private def handAbility (card : CardDef) : Option Bool := do
  let (s, id) ← placeInHand (board card) payer card
  let paid ← runActions s [⟨.player payer, .activateAbility id 0⟩]
  let resolved ← runActions paid passBoth
  return (resolved.zone (.player payer .hand)).isEmpty && (ownTokens resolved payer rune).length == 1 &&
    (resolved.poolOf payer).actionPoints == 1

private def runic := [FabCards.IAR.IAR_146_R, FabCards.IAR.IAR_147_Y, FabCards.IAR.IAR_148_B,
  FabCards.IAR.IAR_149_R, FabCards.IAR.IAR_150_Y, FabCards.IAR.IAR_151_B]

#guard runic.all fun card => pay card 0 == some true && pay card 1 == some true &&
  pay card 2 == some true && handAbility card == some true
#guard [FabCards.IAR.IAR_126_R, FabCards.IAR.IAR_127_Y, FabCards.IAR.IAR_128_B,
        FabCards.IAR.IAR_132_R, FabCards.IAR.IAR_133_Y, FabCards.IAR.IAR_134_B].all
  fun card => pay card 1 .banished == some true


private def attackAfterPayment (card : CardDef) : Option Bool := do
  let ready := createTokens (board card) payer rune.id 1
  let (s, id) ← placeInHand ready payer card
  let paid ← runActions s [⟨.player payer, .playCard id⟩]
  let resolved ← runActions paid passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return paid.pendingTriggers.isEmpty && linkAttackPower resolved link == (card.front.power.getD 0).toNat + 2 &&
    resolved.lifeOf opponent == 20 && (ownTokens resolved payer rune).isEmpty

#guard attackAfterPayment FabCards.IAR.IAR_146_R == some true

end FabTest.UsurpSimulations
