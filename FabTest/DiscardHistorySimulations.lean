module

import FabCards.CRU
import FabCards.DYN
import FabCards.HVY
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.DYN
meta import FabCards.HVY
meta import FabTest.CruSimulationFixtures

namespace FabTest.DiscardHistorySimulations

open Fab FabTest.CruSimulationFixtures

private def six := FabCards.WTR.WTR_189_Y
private def five := FabCards.WTR.WTR_190_B
private def armor := FabCards.WTR.WTR_041
private def ordinary := FabCards.WTR.WTR_203_R
private def brute := FabCards.CRU.CRU_013_R

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[six, five, armor, ordinary, brute] ++ cards⟩,
      turn := 6, active := some payer, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 18, actionPoints := 3 }

private def discard (s : GameState) (seat : PlayerId) (card : CardDef) : Option GameState := do
  let (s, _) ← placeInHand s seat card
  let frame := Frame.run opponent ⟨0⟩ false [] [.prim (.discardRandom (.seated seat) (.const 1))]
  let (result, events) ← (advance 64 { s with pending := frame :: s.pending } []).toOption
  if events.any (fun | .discarded player _ => player == seat | _ => false) then some result else none

private def play (source : ObjId) : Action := ⟨.player payer, .playCard source⟩

private def attack (s : GameState) (action : Action) : Option (GameState × ChainLink) := do
  let defended ← runActions s (action :: (passBoth ++ passBoth))
  let link ← defended.combat.bind CombatChain.activeLink?
  return (defended, link)

private def completeLink (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def resetHistory : Option Bool := do
  let s ← discard (board []) payer six
  let snap := s.snapshot
  let (next, _) ← (advance 64 { s with pending := [.endTurnCleanup payer] } []).toOption
  return s.discardedSixPowerThisTurn == [payer] && next.discardedSixPowerThisTurn.isEmpty &&
    snap.discardedSixPowerThisTurn == [payer]

#guard resetHistory == some true

private def conditionalAttack (card : CardDef) (dominate : Bool) (seat : PlayerId)
    (qualifies : Bool) : Option Bool := do
  let s ← discard (board [card]) seat (if qualifies then six else five)
  let (s, source) ← placeInHand s payer card
  let (defending, link) ← attack s (play source)
  let applies := qualifies && seat == payer
  let base := (card.front.power.getD 0).toNat
  return linkHasKeyword defending link .dominate == (dominate && applies) &&
    linkAttackPower defending link == base + (if !dominate && applies then 1 else 0)

#guard [(FabCards.CRU.CRU_013_R, true), (FabCards.CRU.CRU_014_Y, true), (FabCards.CRU.CRU_015_B, true),
  (FabCards.CRU.CRU_016_R, false), (FabCards.CRU.CRU_017_Y, false), (FabCards.CRU.CRU_018_B, false)].all
  fun (card, dominate) => [payer, opponent].all fun seat => [false, true].all fun qualifies =>
    conditionalAttack card dominate seat qualifies == some true

private def weapon (card : CardDef) (isClaw qualifies : Bool) : Option Bool := do
  let s ← discard (board [card]) payer (if qualifies then six else five)
  let (s, id) ← placeCard s payer .weapon card
  let (defending, link) ← attack s ⟨.player payer, .attackWeapon id⟩
  let settled ← completeLink defending
  let base := (card.front.power.getD 0).toNat
  return linkAttackPower defending link == base + (if !isClaw && qualifies then 1 else 0) &&
    linkHasKeyword defending link .goAgain == (isClaw && qualifies) &&
    (settled.poolOf payer).actionPoints == (if isClaw && qualifies then 3 else 2) &&
    (settled.poolOf payer).resources == 16 && settled.activatedThisTurn == [(id, 0)]

#guard [true, false].all fun qualifies =>
  weapon FabCards.CRU.CRU_004 true qualifies == some true &&
  weapon FabCards.HVY.HVY_006 false qualifies == some true

private def bigHorn (card : CardDef) (handDefenders : Nat) : Option Bool := do
  let (s, equip) ← placeCard (board [card]) opponent .chest armor
  let (s, first) ← placeInHand s opponent ordinary
  let (s, second) ← placeInHand s opponent ordinary
  let (s, source) ← placeInHand s payer card
  let rejected := !(step 64 s (play source)).isOk ||
    (step 64 s (play source)).toOption.any (fun (next, _) =>
      next.zone .stack == [] && next.zone (.player payer .hand) == [source])
  let (s, _) ← placeInHand s payer five
  let (waiting, _) ← attack s (play source)
  let defend id : Action := ⟨.player opponent, .defendCard id⟩
  let assigned ← runActions waiting (defend equip :: ([first, second].take handDefenders).map defend)
  let link ← assigned.combat.bind CombatChain.activeLink?
  let done ← completeLink assigned
  return rejected && nonEquipmentDefenderCount assigned link == handDefenders &&
    linkHasKeyword assigned link .goAgain == (handDefenders < 2) &&
    (done.poolOf payer).actionPoints == (if handDefenders < 2 then 3 else 2) &&
    (done.zone (.player payer .graveyard)).length == 1

#guard [FabCards.CRU.CRU_010_R, FabCards.CRU.CRU_011_Y, FabCards.CRU.CRU_012_B].all
  fun card => [0, 1, 2].all fun count => bigHorn card count == some true

private def savageBeatdown (qualifies : Bool) : Option Bool := do
  let card := FabCards.DYN.DYN_007_R
  let (s, _) ← placeInHand (board [card]) payer six
  let (s, unavailable) ← placeInHand s payer card
  let blocked := !(step 64 s (play unavailable)).isOk
  let recorded ← discard (board [card]) payer six
  let (recorded, _) ← placeInHand recorded payer (if qualifies then six else five)
  let (recorded, source) ← placeInHand recorded payer card
  let announced ← runActions recorded [play source]
  let layer ← (announced.zone .stack).head?
  let (defending, link) ← runActions announced (passBoth ++ passBoth) >>= fun ready => do
    let active ← ready.combat.bind CombatChain.activeLink?
    return (ready, active)
  let amount := if qualifies then 12 else 6
  return blocked && (announced.characteristics layer).bind (·.power) == some (Int.ofNat amount) &&
    linkAttackPower defending link == amount

#guard [true, false].all fun qualifies => savageBeatdown qualifies == some true

private def grunting (card : CardDef) (amount : Nat) : Option Bool := do
  let (unprepared, source) ← placeInHand (board [card]) payer card
  let s ← discard (board [card]) payer six
  let (s, spell) ← placeInHand s payer card
  let (s, unrelated) ← placeInHand s payer ordinary
  let (s, chosen) ← placeInHand s payer brute
  let empowered ← runActions s (play spell :: passBoth)
  let (ordinaryLink, plain) ← attack empowered (play unrelated)
  let between ← completeLink ordinaryLink
  let (boosted, link) ← attack between (play chosen)
  return !(step 64 unprepared (play source)).isOk && (empowered.poolOf payer).actionPoints == 3 &&
    linkAttackPower ordinaryLink plain == (ordinary.front.power.getD 0).toNat &&
    linkAttackPower boosted link == (brute.front.power.getD 0).toNat + amount

#guard [(FabCards.DYN.DYN_022_R, 4), (FabCards.DYN.DYN_023_Y, 3), (FabCards.DYN.DYN_024_B, 2)].all
  fun (card, amount) => grunting card amount == some true

end FabTest.DiscardHistorySimulations
