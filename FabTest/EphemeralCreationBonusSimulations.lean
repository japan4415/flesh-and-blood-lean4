module

import FabCards.DYN
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.EphemeralCreationBonusSimulations

open Fab FabTest.CruSimulationFixtures

private def billowing := FabCards.PEN.PEN_272_B
private def spreading := FabCards.PEN.PEN_274_B
private def tiger := FabCards.DYN.DYN_065
private def ordinary := FabCards.WTR.WTR_203_R

private def board : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[billowing, spreading, tiger, ordinary]⟩, active := some payer,
      turn := 6, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 4 }

private def play (s : GameState) (source : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard source⟩ :: passBoth)

private def create (s : GameState) (creator : PlayerId) (card : CardDef) (count : Int) :
    Option (GameState × List Event) :=
  let effect := Effect.prim (.createCard (.seated payer) card.id (.const count) .hand)
  (advance 64 { s with pending := .run creator ⟨0⟩ false [] [effect] :: s.pending } []).toOption

private def checkMist : Option Bool := do
  let (s, first) ← placeInHand board payer billowing
  let (s, second) ← placeInHand s payer spreading
  let (s, attack) ← placeInHand s payer ordinary
  let prepared ← play s first >>= (play · second)
  let (empty, noneCreated) ← create prepared payer tiger 0
  let (other, madeNormal) ← create empty payer ordinary 1
  let (rival, madeRival) ← create other opponent tiger 1
  let (adjusted, amplified) ← create rival payer tiger 2
  let (settled, ordinaryBatch) ← create adjusted payer tiger 1
  let announced ← runActions settled (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))
  let link ← announced.combat.bind CombatChain.activeLink?
  let countEvents (events : List Event) (creator : PlayerId) (card : CardDef) :=
    (events.filter fun
      | .cardCreated byPlayer owner _ id dest =>
        byPlayer == creator && owner == payer && id == card.id && dest == .player payer .hand
      | _ => false).length
  return noneCreated.isEmpty && countEvents madeNormal payer ordinary == 1 &&
    countEvents madeRival opponent tiger == 1 && countEvents amplified payer tiger == 4 &&
    countEvents ordinaryBatch payer tiger == 1 &&
    settled.physIds == s.physIds && linkAttackPower announced link == 5 &&
    linkHasKeyword announced link .goAgain

#guard checkMist == some true

end FabTest.EphemeralCreationBonusSimulations
