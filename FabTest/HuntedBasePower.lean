module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.HuntedBasePower

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (base : Int) : CardDef :=
  { id := ⟨"Fixture base-power attack"⟩
    front := {
      name := "Fixture base-power attack", types := [.action], subtypes := [.attack], power := some base,
      cost := some { actionPoints := 1 } } }

private def boost : CardDef :=
  { id := ⟨"Fixture bonus reaction"⟩
    front := {
      name := "Fixture bonus reaction", types := [.attackReaction], cost := some {},
      playEffect := some { body := .grant (.obj .currentAttack) (.addPower (.const 3)) .thisChainLink } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [boost]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def reactionWindow (card : CardDef) (base : Int) (owner : PlayerId) : Option (GameState × ObjId) := do
  let source := strike base
  let (s, hand) ← placeInHand (board [card, source]) owner card
  let (s, attack) ← placeInHand s payer source
  let (s, bonus) ← placeInHand s payer boost
  let attacking ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let reacting ← runActions attacking ([other .defendDone] ++ passBoth)
  let ready ← runActions reacting (act (.playCard bonus) :: passBoth)
  return (ready, hand)

private def nip (base : Int) : Option Bool := do
  let card := HNT.HNT_239_B
  let (ready, reaction) ← reactionWindow card base payer
  let action := act (.playCard reaction)
  let allowed := (legalActions ready).contains action
  let finished ← if allowed then runActions ready (action :: passBoth) else some ready
  let link ← finished.combat.bind CombatChain.activeLink?
  return card.front.wfBool && allowed == (base <= 3) &&
    linkAttackPower finished link == (base + (if base <= 3 then 4 else 3)).toNat

#guard [3, 4].all fun base => nip base == some true

private def context (base : Int) : Option Bool := do
  let card := HNT.HNT_238_B
  let (ready, reaction) ← reactionWindow card base opponent
  let priority ← runActions ready [act .pass]
  let action := other (.playCard reaction)
  let allowed := (legalActions priority).contains action
  let finished ← if allowed then runActions priority (action :: passBoth.reverse) else some priority
  let link ← finished.combat.bind CombatChain.activeLink?
  return card.front.wfBool && allowed == (base <= 3) &&
    linkTotalDefense finished link == (if base <= 3 then 3 else 0)

#guard [3, 4].all fun base => context base == some true

private def outed (marked : Option PlayerId) : Option Bool := do
  let card := HNT.HNT_235_R
  let s := { board [card] with markedPlayers := marked.toList }
  let (s, hand) ← placeInHand s payer card
  let action := act (.playCard hand)
  let allowed := (legalActions s).contains action
  if marked == some payer then return !allowed
  let finished ← runActions s (action :: passBoth)
  let link ← finished.combat.bind CombatChain.activeLink?
  return card.front.wfBool && allowed && linkAttackPower finished link == (if marked == some opponent then 4 else 3)

#guard [none, some payer, some opponent].all fun marked => outed marked == some true

end FabTest.HuntedBasePower
