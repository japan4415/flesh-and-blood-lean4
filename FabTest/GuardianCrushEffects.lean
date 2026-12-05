module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.GuardianCrushEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def filler := WTR.WTR_203_R
private def other := WTR.WTR_206_R

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[filler, other, WTR.WTR_075] ++ cards⟩, active := some payer,
      turn := 4, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 12 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def finishAttack (s : GameState) (id : ObjId) (blocker : Option ObjId := none) : Option GameState :=
  let blocks := blocker.toList.map fun block => Action.mk (.player opponent) (.defendCard block)
  runActions s ([play id] ++ passBoth ++ passBoth ++ blocks ++
    [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)

private def testament (count : Nat) : Option Bool := do
  let shield := MPG.MPG_004
  let (s, id) ← placeCard (board [shield]) payer .weapon shield
  let s := createTokens (createTokens s payer WTR.WTR_075.id count) opponent WTR.WTR_075.id 6
  let defense := if 6 ≤ count then 5 else if 3 ≤ count then 3 else 1
  return shield.wfBool && objEffectiveDefense s id == some defense

#guard [0, 2, 3, 5, 6, 8].all fun count => testament count == some true

private def newHand (blocked : Bool) : Option Bool := do
  let card := MPG.MPG_018_R
  let blocker : CardDef :=
    { id := ⟨"guardian-crush-block"⟩, front := { name := "Fixture block", types := [.block], defense := some 7 } }
  let (s, hand) ← placeInHand (board [card, blocker]) payer card
  let (s, block) ← placeInHand s opponent blocker
  let (s, _) ← placeInHand s opponent filler
  let (s, _) ← placeCard s opponent .deck other
  let (s, _) ← placeCard s opponent .deck other
  let damage ← finishAttack s hand (if blocked then some block else none)
  let finished ← if blocked then some damage else resolveSingleTrigger damage
  return card.wfBool && damage.pendingTriggers.length == (if blocked then 0 else 1) &&
    finished.drewCardThisTurn.contains opponent == !blocked &&
    (finished.zone (.player opponent .hand)).length == (if blocked then 1 else 2) &&
    (finished.zone (.player opponent .graveyard)).length == (if blocked then 0 else 2)

#guard [true, false].all fun blocked => newHand blocked == some true

private def leaveDent (guardian : Bool) : Option Bool := do
  let card := MPG.MPG_020_B
  let striker : CardDef :=
    { id := ⟨"guardian-crush-strike"⟩
      front := { name := "Fixture strike", types := [.action], subtypes := [.attack],
                 supertypes := [.class_ (if guardian then .guardian else .brute)],
                 cost := some { actionPoints := 1 }, power := some 5 } }
  let (s, action) ← placeInHand (board [card, striker]) payer card
  let (s, attack) ← placeInHand s payer striker
  let s ← (List.range 5).foldlM (fun state _ => (placeCard state opponent .deck filler).map Prod.fst) s
  let prepared ← runActions s (play action :: passBoth)
  let hit ← finishAttack prepared attack
  let resolved ← if guardian then resolveSingleTrigger hit else some hit
  return card.wfBool && hit.pendingTriggers.length == (if guardian then 1 else 0) &&
    (resolved.zone (.player opponent .deck)).length == (if guardian then 1 else 5)

#guard [true, false].all fun guardian => leaveDent guardian == some true

private def changeAuras (card : CardDef) (guardian transfer : Bool) : Option Bool := do
  let hero : CardDef :=
    { id := ⟨"guardian-crush-target"⟩
      front := { name := "Fixture hero", types := [.hero],
                 supertypes := [.class_ (if guardian then .guardian else .brute)] } }
  let aura : CardDef :=
    { id := ⟨"guardian-crush-aura"⟩
      front := { name := "Fixture aura", types := [.action], subtypes := [.aura] } }
  let (s, _) ← placeCard (board [card, hero, aura]) opponent .hero hero
  let (s, permanent) ← placeCard s opponent .permanent aura
  let (s, _) ← placeCard s payer .permanent aura
  let s := if transfer then s else createTokens s opponent WTR.WTR_075.id 2
  let (s, hand) ← placeInHand s payer card
  let damage ← finishAttack s hand
  let queued ← if guardian then resolveSingleTrigger damage else some damage
  let done ← if guardian && transfer then runActions queued [⟨.player payer, .pickMode 0⟩] else some queued
  return card.wfBool && damage.pendingTriggers.length == (if guardian then 1 else 0) &&
    (done.locate permanent == some (.player opponent .permanent)) == !guardian &&
    controlledPermanentCount done payer aura.id == (if guardian && transfer then 2 else 1) &&
    controlledPermanentCount done opponent WTR.WTR_075.id == (if !transfer && !guardian then 2 else 0)

#guard [true, false].all fun guardian =>
  changeAuras MPG.MPG_027_R guardian false == some true &&
  changeAuras MPG.MPG_030_Y guardian true == some true

private def knock (defense : Nat) : Option Bool := do
  let card := MPG.BDD_008_R
  let hero : CardDef := { id := ⟨"tap-crush-hero"⟩, front := { name := "Target hero", types := [.hero] } }
  let blocker : CardDef :=
    { id := ⟨"tap-crush-block"⟩, front := { name := "Fixture block", types := [.block], defense := some defense } }
  let (s, attacker) ← placeCard (board [card, hero, blocker]) payer .hero hero
  let (s, victim) ← placeCard s opponent .hero hero
  let (s, hand) ← placeInHand s payer card
  let (s, block) ← placeInHand s opponent blocker
  let damage ← finishAttack s hand (some block)
  let crush := defense ≤ 4
  let result ← if crush then resolveSingleTrigger damage else some damage
  return card.wfBool && damage.lifeOf opponent == 40 - Int.ofNat (8 - defense) &&
    damage.pendingTriggers.length == (if crush then 1 else 0) &&
    (result.obj? attacker).any (!·.tapped) && (result.obj? victim).any (·.tapped == crush)

#guard [3, 4, 5, 8].all fun defense => knock defense == some true

private def smelt (guardian : Bool) : Option Bool := do
  let card := MPG.MPG_028_R
  let hero : CardDef := {
    id := ⟨"smelting-hero"⟩
    front := {
      name := "Target hero", types := [.hero],
      supertypes := [.class_ (if guardian then .guardian else .brute)] } }
  let equipment : CardDef :=
    { id := ⟨"smelting-equipment"⟩, front := { name := "Equipment", types := [.equipment], defense := some 1 } }
  let (s, _) ← placeCard (board [card, hero, equipment]) opponent .hero hero
  let (s, damagedHead) ← placeCard s opponent .head equipment
  let (s, damagedChest) ← placeCard s opponent .chest equipment
  let (s, soundArms) ← placeCard s opponent .arms equipment
  let (s, ownHead) ← placeCard s payer .head equipment
  let s := [damagedHead, damagedChest, ownHead].foldl
    (fun state id => updateSingleObject state id (·.addCounterVal .minusOneDefense 1)) s
  let (s, hand) ← placeInHand s payer card
  let hit ← finishAttack s hand
  let done ← if guardian then resolveSingleTrigger hit else some hit
  return card.wfBool && hit.pendingTriggers.length == (if guardian then 1 else 0) &&
    (done.zone (.player opponent .graveyard)).length == (if guardian then 2 else 0) &&
    (done.locate damagedHead == some (.player opponent .head)) == !guardian &&
    (done.locate damagedChest == some (.player opponent .chest)) == !guardian &&
    done.locate soundArms == some (.player opponent .arms) &&
    done.locate ownHead == some (.player payer .head)

#guard [false, true].all fun guardian => smelt guardian == some true

end FabTest.GuardianCrushEffects
