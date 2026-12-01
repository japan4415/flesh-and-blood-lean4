module

import FabCards.CRU
import FabCards.DTD
import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.DTD
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.PublicCombatCardTargetSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attackCard (name : String) (cost : Nat) (types : List Supertype := []) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], supertypes := types
      cost := some { resources := cost, actionPoints := 1 }, power := some 5, defense := some 3 } }

private def herald : CardDef := attackCard "Fixture Herald" 1
private def earth : CardDef := attackCard "Fixture Earth" 1 [.talent .earth]
private def ordinary : CardDef := attackCard "Fixture ordinary" 2

private def board (source : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[source, herald, earth, ordinary]⟩, active := some payer, turn := 5,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 10 }

private def arenaCard (s : GameState) (owner : PlayerId) (card : CardDef) :
    Option (GameState × ObjId) := do
  let (s, id) ← placeInHand s owner card
  moveObj s id .combatChain .top false

private structure Fixture where
  state : GameState
  activeAttack : ObjId
  activeDefense : ObjId
  previousAttack : ObjId
  previousDefense : ObjId

private def chain (source : CardDef) : Option Fixture := do
  let (s, earlier) ← arenaCard (board source) payer herald
  let (s, earlierDefense) ← arenaCard s opponent earth
  let (s, active) ← arenaCard s payer ordinary
  let (s, activeDefense) ← arenaCard s opponent herald
  let current : ChainLink := {
    linkId := ⟨2⟩, attacker := payer, defender := opponent, attack := some active
    attackLki := captureLki s active payer, defending := [activeDefense] }
  let previous : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some earlier
    attackLki := captureLki s earlier payer, defending := [earlierDefense] }
  return ⟨{ s with combat := some { step := .reaction, links := [current, previous] } },
    active, activeDefense, earlier, earlierDefense⟩

private def select (s : GameState) (source : CardDef) (target : ObjId)
    (expected : List ObjId) : Option GameState := do
  let (s, id) ← placeInHand s payer source
  let declared ← runActions s [⟨.player payer, .playCard id⟩]
  let .choosePlayObject _ layer _ _ _ candidates :: _ := declared.pending | none
  if candidates.length != expected.length || !expected.all candidates.contains then none else
  let chosen := ⟨Actor.player payer, ActionKind.pickObjectTarget target⟩
  let (paid, events) ← (step 64 declared chosen).toOption
  if !(events.contains (.targetedCombatCard layer target) ||
       events.contains (.targetedDefendingCard layer target)) then none
  else runActions paid passBoth

private def lightning (source : CardDef) (amount : Int) : Option Bool := do
  let b ← chain source
  let (started, id) ← placeInHand b.state payer earth
  let (started, pending) ← moveObj started id .stack .top false
  let expected := [pending, b.activeDefense, b.previousAttack, b.previousDefense]
  let accepted ← select started source pending expected
  let previous ← select started source b.previousDefense expected
  let queued ← (accepted.characteristics pending).bind (·.power)
  let prior ← (previous.characteristics b.previousDefense).bind (·.power)
  let active ← (accepted.characteristics b.activeAttack).bind (·.power)
  return queued == 5 + amount && prior == 5 + amount && active == 5

private def defense (source : CardDef) (amount : Int) (heraldOnly earthOnly : Bool) : Option Bool := do
  let b ← chain source
  let (target, expected) :=
    if heraldOnly then (b.activeDefense, [b.activeDefense, b.previousAttack])
    else if earthOnly then (b.previousDefense, [b.previousDefense])
    else (b.previousDefense, [b.activeDefense, b.previousDefense])
  let affected ← select b.state source target expected
  let d ← (affected.characteristics target).bind (·.defense)
  let a ← (affected.characteristics b.activeAttack).bind (·.defense)
  return d == 3 + amount && a == 3

private def heraldPower (source : CardDef) (amount : Int) (isDefender : Bool)
    (goAgain : Bool) : Option Bool := do
  let b ← chain source
  let target := if isDefender then b.previousDefense else b.activeDefense
  let candidates := if isDefender then [b.previousDefense] else [b.activeDefense, b.previousAttack]
  let affected ← select b.state source target candidates
  let t ← affected.characteristics target
  let untouched ← affected.characteristics b.activeAttack
  return t.power == some (5 + if goAgain then 0 else amount) &&
    untouched.power == some 5 && t.keywords.contains .goAgain == goAgain &&
    affected.activeEffects.any (fun e => e.target == .nextAttack { subtypes := [.angel] } &&
      e.op == .addPower amount) == goAgain

#guard [(ELE.ELE_183_R, 3), (ELE.ELE_184_Y, 2), (ELE.ELE_185_B, 1)].all fun (card, n) =>
  lightning card n == some true

#guard [(CRU.CRU_189_R, 4), (CRU.CRU_190_Y, 3), (CRU.CRU_191_B, 2)].all fun (card, n) =>
  defense card n false false == some true

#guard [(ELE.ELE_125_R, 4), (ELE.ELE_126_Y, 3), (ELE.ELE_127_B, 2)].all fun (card, n) =>
  defense card n false true == some true

#guard [(DTD.DTD_041_R, 5), (DTD.DTD_042_Y, 4), (DTD.DTD_043_B, 3)].all fun (card, n) =>
  defense card n true false == some true

#guard [(DTD.DTD_032_R, 3), (DTD.DTD_033_Y, 2), (DTD.DTD_034_B, 1)].all fun (card, n) =>
  heraldPower card n false true == some true

#guard [(DTD.DTD_035_R, 4), (DTD.DTD_036_Y, 3), (DTD.DTD_037_B, 2)].all fun (card, n) =>
  heraldPower card n false false == some true

#guard [(DTD.DTD_038_R, -3), (DTD.DTD_039_Y, -2), (DTD.DTD_040_B, -1)].all fun (card, n) =>
  heraldPower card n true false == some true

#guard cardFaceMatches { nameContains := some "Herald of" } { name := "HeRaLd of the dawn" }
#guard !(cardFaceMatches { nameContains := some "Herald" } { name := "Heraldic tool" })

end FabTest.PublicCombatCardTargetSimulations
