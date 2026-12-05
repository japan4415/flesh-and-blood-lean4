module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprFreezeSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR

private def action : Ability :=
  .activated .instant false {} [] none false { body := .prim (.gainResource .controller (.const 1)) }

private def hero : CardDef :=
  { id := ⟨"Freeze test hero"⟩
    front := {
      name := "Freeze test hero"
      types := [.hero]
      life := some 30
      abilities := [action] } }

private def gear : CardDef :=
  { id := ⟨"Freeze test head equipment"⟩
    front := {
      name := "Freeze test head equipment"
      types := [.equipment]
      subtypes := [.head]
      defense := some 2
      abilities := [action] } }

private def weapon : CardDef :=
  { id := ⟨"Freeze test sword"⟩
    front := {
      name := "Freeze test sword"
      types := [.weapon]
      subtypes := [.sword]
      power := some 2
      abilities := [FabCards.WTR.weaponAttackAbility 0] } }

private def ally : CardDef :=
  { id := ⟨"Freeze test Ally"⟩
    front := {
      name := "Freeze test Ally"
      types := [.action]
      subtypes := [.ally]
      life := some 9
      power := some 2
      abilities := [action] } }

private def witness : CardDef :=
  { id := ⟨"Freeze test Ice card"⟩
    front := {
      name := "Freeze test Ice card"
      types := [.action]
      supertypes := [.talent .ice]
      cost := some { actionPoints := 1 } } }

private def board (spell : CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[spell, hero, gear, weapon, ally, witness]⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 1 }
  funded.setPool opponent { resources := 4, actionPoints := 1 }

private def placeArsenal (s : GameState) (p : PlayerId) (card : CardDef) : Option (GameState × ObjId) := do
  let (s, id) ← placeCard s p .arsenal card
  return (updateSingleObject s id fun object => { object with faceDown := true }, id)

private def choose (p : PlayerId) (index : Nat) : Action := ⟨.player p, .pickMode index⟩

private def playFused (s : GameState) (spell : CardDef) (target : ObjId) (fuse : Bool) :
    Option GameState := do
  let (s, spellId) ← placeInHand s payer spell
  let (s, reveal) ← placeInHand s payer witness
  let casting ← runActions s [⟨.player payer, .playCard spellId⟩, ⟨.player payer, .pickObjectTarget target⟩,
    ⟨.player payer, .pickMay fuse⟩]
  let paid ← if fuse then runActions casting [⟨.player payer, .pickHandCostCard reveal⟩] else some casting
  runActions paid passBoth

private def encase (fuse prevent : Bool) : Option Bool := do
  let (s, target) ← placeCard (board UPR_104_R) opponent .hero hero
  let (s, armor) ← placeCard s opponent .head gear
  let (s, sword) ← placeCard s opponent .weapon weapon
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let (s, caster) ← placeCard s payer .hero hero
  let shield := if prevent then 3 else 0
  let guarded := (execPrim s opponent target [] (.preventNextDamage .controller (.const shield) .thisTurn)).1
  let done ← playFused guarded UPR_104_R target fuse
  let otherTurn := ({ done with active := some opponent, pending := [.priority opponent 0] }).startTurnEffects
  let nextTurn := ({ otherTurn with active := some payer }).startTurnEffects
  let enabled := fun id => (legalActions otherTurn).contains ⟨.player opponent, .activateAbility id 0 none⟩
  let freezes := fuse && !prevent
  return otherTurn.isFrozen target == freezes && otherTurn.isFrozen armor == freezes &&
    !otherTurn.isFrozen theirAlly && !otherTurn.isFrozen sword && !otherTurn.isFrozen caster &&
    enabled target == !freezes && enabled armor == !freezes && !nextTurn.isFrozen target && !nextTurn.isFrozen armor

#guard [false, true].all fun fused => [false, true].all fun prevented => encase fused prevented == some true

private def icebindScenario (spell : CardDef) (fuse : Bool) : Option Bool := do
  let (s, target) ← placeCard (board spell) opponent .hero hero
  let (s, inArsenal) ← placeArsenal s opponent witness
  let (s, inHand) ← placeInHand s opponent witness
  let done ← playFused s spell target fuse
  let otherTurn := ({ done with active := some opponent }).startTurnEffects
  return otherTurn.isFrozen inArsenal == fuse && !otherTurn.isFrozen inHand &&
    !otherTurn.isFrozen target && canPlayCard otherTurn opponent inArsenal == !fuse &&
    canPlayCard otherTurn opponent inHand &&
    (otherTurn.obj? inArsenal).any (·.faceDown)

#guard [UPR_119_R, UPR_120_Y, UPR_121_B].all fun card =>
  [false, true].all fun fused => icebindScenario card fused == some true

private def cold (spell : CardDef) (cost : Nat) (pay fromArsenal freezeAlly : Bool) : Option Bool := do
  let (s, target) ← placeCard (board spell) opponent .hero hero
  let (s, theirAlly) ← placeCard s opponent .permanent ally
  let (s, obscured) ← placeArsenal s opponent witness
  let (s, _) ← placeCard s payer .deck witness
  let (s, spellId) ← if fromArsenal then placeArsenal s payer spell else placeInHand s payer spell
  let choice ← runActions s ([⟨.player payer, .playCard spellId⟩, ⟨.player payer, .pickHeroTarget opponent⟩] ++ passBoth)
  let opting ← runActions choice [⟨.player opponent, .pickMay pay⟩]
  let done ← if pay then some opting else runActions opting [choose payer (if freezeAlly then 1 else 0)]
  let otherTurn := ({ done with active := some opponent, pending := [.priority opponent 0] }).startTurnEffects
  return !done.isFrozen target && done.isFrozen theirAlly == (!pay && freezeAlly) &&
    done.isFrozen obscured == (!pay && !freezeAlly) &&
    (legalActions otherTurn).contains ⟨.player opponent, .activateAbility theirAlly 0 none⟩ == (pay || !freezeAlly) &&
    (done.poolOf opponent).resources == 4 - (if pay then cost else 0) &&
    (done.zone (.player payer .hand)).length == (if fromArsenal then 1 else 0) &&
    (done.poolOf payer).actionPoints == 1

#guard [(UPR_147_R, 3), (UPR_148_Y, 2), (UPR_149_B, 1)].all fun (card, cost) =>
  [false, true].all fun pay => [false, true].all fun arsenal => [false, true].all fun ally =>
    cold card cost pay arsenal ally == some true

private def glacial (freezeArsenal freezeAlly : Bool) : Option Bool := do
  let (s, horns) ← placeCard (board UPR_137) payer .head UPR_137
  let (s, theirs) ← placeCard s opponent .permanent ally
  let (s, mine) ← placeCard s payer .permanent ally
  let (s, obscured) ← placeArsenal s opponent witness
  let choosing ← runActions s (⟨.player payer, .activateAbility horns 0 none⟩ :: passBoth)
  let done ← runActions choosing [choose payer 1, choose payer (if freezeArsenal then 0 else 1),
    choose payer (if freezeAlly then 0 else 1)]
  return (done.locate horns).isNone && done.isFrozen obscured == freezeArsenal &&
    done.isFrozen theirs == freezeAlly && !done.isFrozen mine && (done.poolOf payer).actionPoints == 1

#guard [false, true].all fun arsenal => [false, true].all fun ally => glacial arsenal ally == some true

private def overlappingFreezes : Option Bool := do
  let (s, sword) ← placeCard (board UPR_137) payer .weapon weapon
  let first := (execPrim s payer sword [] (.freezeChosenObject sword)).1
  let both := (execPrim first opponent sword [] (.freezeChosenObject sword)).1
  let otherStart := ({ both with active := some opponent }).startTurnEffects
  let ownStart := ({ otherStart with active := some payer }).startTurnEffects
  return canAttackWithWeapon s payer sword && !canAttackWithWeapon both payer sword &&
    otherStart.isFrozen sword && !ownStart.isFrozen sword && canAttackWithWeapon ownStart payer sword

#guard overlappingFreezes == some true

private def expandedArsenal : CardDef :=
  { witness with
    id := ⟨"Freeze test extra arsenal"⟩
    front :=
      { name := "Freeze test extra arsenal"
        types := [.action], subtypes := [.aura]
        abilities := [.static_ none .self_ .extraArsenalWithFaceUpCard] } }

private def frozenArsenalDestruction (spell : CardDef) (fuse prevent : Bool) : Option Bool := do
  let initial := board spell
  let initial := { initial with cards := ⟨expandedArsenal :: initial.cards.cards⟩ }
  let (s, target) ← placeCard initial opponent .hero hero
  let (s, _) ← placeCard s opponent .permanent expandedArsenal
  let (s, _) ← placeCard s opponent .permanent expandedArsenal
  let (s, unfrozen) ← placeCard s opponent .arsenal witness
  let (s, first) ← placeArsenal s opponent witness
  let (s, second) ← placeArsenal s opponent witness
  let s := (execPrim s payer target [] (.freezeChosenObject first)).1
  let s := (execPrim s payer target [] (.freezeChosenObject second)).1
  let guarded := if prevent then
    (execPrim s opponent target [] (.preventNextDamage .controller (.const 5) .thisTurn)).1
    else s
  let openChoice ← playFused guarded spell target fuse
  let done ← if fuse then runActions openChoice [choose payer 0] else some openChoice
  let expectedDamage := if prevent then 0 else if spell.id == UPR_110_R.id then 5
    else if spell.id == UPR_111_Y.id then 4 else 3
  return done.lifeOf opponent == 30 - expectedDamage && (done.locate second).isNone == fuse &&
    (done.locate first).isSome && (done.locate unfrozen).isSome &&
    (done.zone (.player opponent .graveyard)).length == (if fuse then 1 else 0)

#guard [UPR_110_R, UPR_111_Y, UPR_112_B].all fun spell =>
  [false, true].all fun fuse => [false, true].all fun prevent =>
    frozenArsenalDestruction spell fuse prevent == some true

private def frozenAllyDestruction (frozen fuse : Bool) : Option Bool := do
  let (s, target) ← placeCard (board UPR_112_B) opponent .permanent ally
  let (s, untouchedArsenal) ← placeArsenal s opponent witness
  let s := (execPrim s payer target [] (.freezeChosenObject untouchedArsenal)).1
  let s := if frozen then (execPrim s payer target [] (.freezeChosenObject target)).1 else s
  let done ← playFused s UPR_112_B target fuse
  return (done.locate target).isNone == (frozen && fuse) && done.isFrozen untouchedArsenal &&
    (if frozen && fuse then (done.zone (.player opponent .graveyard)).length == 1 else
      (done.obj? target).bind (·.life) == some 6) &&
    done.lifeOf opponent == 30

#guard [false, true].all fun frozen => [false, true].all fun fuse =>
  frozenAllyDestruction frozen fuse == some true

private def iceAffliction : CardDef :=
  { witness with
    id := ⟨"Freezing Point test Ice affliction"⟩
    front := { witness.front with name := "Freezing Point test Ice affliction", subtypes := [.affliction] } }

private def tokenBoard (spell : CardDef) : GameState :=
  let s := board spell
  { s with cards := ⟨s.cards.cards ++ [FabCards.ELE.ELE_111, iceAffliction]⟩ }

private def frostbite (s : GameState) (p : PlayerId) (src : ObjId) (count : Nat) : GameState :=
  (execPrim s p src [] (.createToken .controller FabCards.ELE.ELE_111.id count)).1

private def playHeroFusion (s : GameState) (spell : CardDef) (fuse : Bool) (x : Option Nat := none) :
    Option (GameState × GameState) := do
  let (s, spellId) ← placeInHand s payer spell
  let (s, reveal) ← placeInHand s payer witness
  let targeting ← runActions s [⟨.player payer, .playCard spellId⟩, ⟨.player payer, .pickHeroTarget opponent⟩]
  let variablePaid ← match x with
    | none => some targeting
    | some n => runActions targeting [⟨.player payer, .pickVariableResources (some n)⟩]
  let casting ← runActions variablePaid [⟨.player payer, .pickMay fuse⟩]
  let paid ← if fuse then runActions casting [⟨.player payer, .pickHandCostCard reveal⟩] else some casting
  let done ← runActions paid passBoth
  return (paid, done)

private def freezingPoint (fuse : Bool) : Option Bool := do
  let (s, target) ← placeCard (tokenBoard UPR_105_R) opponent .hero hero
  let (s, armor) ← placeCard s opponent .head gear
  let (s, curse) ← placeCard s opponent .permanent iceAffliction
  let (s, arsenal) ← placeArsenal s opponent witness
  let (s, _) ← placeCard s payer .permanent iceAffliction
  let (s, _) ← placeCard s opponent .permanent ally
  let s := frostbite s opponent target 2
  let s := (execPrim s payer target [] (.freezeHeroAndEquipment (.seated opponent))).1
  let s := (execPrim s payer target [] (.freezeChosenObject curse)).1
  let s := (execPrim s payer target [] (.freezeChosenObject armor)).1
  let s := (execPrim s payer target [] (.freezeChosenObject arsenal)).1
  let (_, done) ← playHeroFusion s UPR_105_R fuse
  return done.lifeOf opponent == (if fuse then 20 else 25) && done.isFrozen arsenal

#guard [false, true].all fun fuse => freezingPoint fuse == some true

private def iceEternal (fuse : Bool) (x : Nat) : Option Bool := do
  let (s, target) ← placeCard (tokenBoard UPR_109_B) opponent .hero hero
  let s := frostbite s opponent target 2
  let (paid, done) ← playHeroFusion s UPR_109_B fuse (some x)
  return (paid.poolOf payer).resources == 8 - 2 * x &&
    controlledPermanentCount done opponent FabCards.ELE.ELE_111.id == 2 + x &&
    done.lifeOf opponent == 30 - (if fuse then Int.ofNat (2 + x) else 0)

#guard [false, true].all fun fuse => [0, 1, 4].all fun x => iceEternal fuse x == some true

end FabTest.UprFreezeSimulations
