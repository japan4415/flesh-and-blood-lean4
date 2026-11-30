module

import FabCards.MON
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.MON
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedBanishSimulations

open Fab FabTest.CruSimulationFixtures

private def attack (shadow : Bool) (resources : Nat) : CardDef :=
  { id := ⟨"shadow-test-attack"⟩
    front :=
      { name := "Banishment test attack"
        types := [.action]
        subtypes := [.attack]
        supertypes := if shadow then [.talent .shadow] else []
        power := some 4
        cost := some { actionPoints := 1, resources } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def playBanish (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeCard s payer .banished card
  let hidden := updateSingleObject s id (fun obj => { obj with faceDown := true })
  let play : Action := ⟨.player payer, .playCard id⟩
  if (legalActions hidden).contains play then none else runActions s (play :: passBoth)

private def openLink (s : GameState) (card : CardDef) : Option (GameState × ChainLink) := do
  let (s, id) ← placeInHand s payer card
  let opened ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← opened.combat.bind CombatChain.activeLink?
  return (opened, link)

private def seeping (spell : CardDef) (cap cost : Nat) : Option Bool := do
  let hit := attack false cost
  let ready ← playBanish (board [spell, hit]) spell
  let (opened, link) ← openLink ready hit
  let eligible := decide (cost ≤ cap)
  return linkAttackPower opened link == 4 + (if eligible then 1 else 0) &&
    linkHasKeyword opened link .goAgain == eligible

#guard [(FabCards.MON.MON_165_R, 2), (FabCards.MON.MON_166_Y, 1), (FabCards.MON.MON_167_B, 0)].all
  fun (spell, cap) => seeping spell cap cap == some true && seeping spell cap (cap + 1) == some true

private def howl (spell : CardDef) (bonus : Nat) : Option Bool := do
  let hit := attack false 0
  let ready ← playBanish (board [spell, hit]) spell
  let (opened, link) ← openLink ready hit
  return linkAttackPower opened link == 4 + bonus

#guard [(FabCards.MON.MON_200_R, 3), (FabCards.MON.MON_201_Y, 2), (FabCards.MON.MON_202_B, 1)].all
  fun (spell, bonus) => howl spell bonus == some true

private def tome : Option Bool := do
  let card := FabCards.MON.MON_194_R
  let draw := attack false 0
  let (s, _) ← placeCard (board [card, draw]) payer .deck draw
  let resolved ← playBanish s card
  let [id] ← some (resolved.zone (.player payer .hand)) | none
  return (resolved.cardDefOf? id).any (·.id == draw.id) && (resolved.zone (.player payer .banished)).isEmpty

#guard tome == some true

private def arcaneHistory (card : CardDef) (damageRecipient : Option PlayerId) (isPower : Bool) : Option Bool := do
  let dealt : List ArcaneDamage := damageRecipient.toList.map fun target =>
    { controller := payer, source := ⟨100⟩, target, amount := 1 }
  let ready := { board [card] with arcaneDamageThisTurn := dealt }
  let opened ← playBanish ready card
  let link ← opened.combat.bind CombatChain.activeLink?
  let eligible := damageRecipient == some opponent
  if isPower then
    return linkAttackPower opened link == (card.front.power.getD 0).toNat + (if eligible then 2 else 0)
  else return linkHasKeyword opened link .goAgain == eligible

#guard [FabCards.MON.MON_171_R, FabCards.MON.MON_172_Y, FabCards.MON.MON_173_B].all fun card =>
  arcaneHistory card none true == some true && arcaneHistory card (some payer) true == some true &&
  arcaneHistory card (some opponent) true == some true

#guard [FabCards.MON.MON_180_R, FabCards.MON.MON_181_Y, FabCards.MON.MON_182_B].all fun card =>
  arcaneHistory card none false == some true && arcaneHistory card (some payer) false == some true &&
  arcaneHistory card (some opponent) false == some true

private def abyssal (card : CardDef) (shadow : Bool) (bonus : Nat) (overpower onHit : Bool) :
    Option Bool := do
  let hit := attack shadow 0
  let ready ← playBanish (board [card, hit]) card
  let (opened, link) ← openLink ready hit
  let granted := link.grantedAbilities.any fun
    | .triggered .onHit _ _ _ { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink, .. } => true
    | _ => false
  return linkAttackPower opened link == 4 + bonus && linkHasKeyword opened link .overpower == overpower &&
    granted == onHit

#guard abyssal FabCards.IAR.IAR_206_B true 1 false false == some true
#guard abyssal FabCards.IAR.IAR_207_B true 0 true false == some true
#guard abyssal FabCards.IAR.IAR_208_B true 0 false true == some true
#guard abyssal FabCards.IAR.IAR_206_B false 0 false false == some true
#guard abyssal FabCards.IAR.IAR_207_B false 0 false false == some true
#guard abyssal FabCards.IAR.IAR_208_B false 0 false false == some true

end FabTest.PrintedBanishSimulations
