module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuspenseSimulations

open Fab FabTest.CruSimulationFixtures

private def attack := FabCards.WTR.WTR_203_R
private def spare := FabCards.WTR.WTR_205_B

private def board (card : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, attack, spare]⟩, active := some payer, turn := 4
      phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 10, actionPoints := 1 }

private def settle (target : Option PlayerId := none) : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    let next := (legalFrameActions s).find? fun action =>
      match action.kind with
      | .pickTriggerStart start => start == payer
      | .pickTrigger _ hero _ _ => hero == target || hero.isNone
      | .pass => !(s.zone .stack).isEmpty
      | _ => false
    if let some action := next then
      settle target fuel (← runActions s [action])
    else some s

private def playAura (s : GameState) (card : CardDef) (target : Option PlayerId := none) :
    Option (GameState × ObjId) := do
  let (ready, id) ← placeInHand s payer card
  let played ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let resolved ← settle target 20 played
  let [aura] ← some (resolved.zone (.player payer .permanent)) | none
  return (resolved, aura)

private def laterTurn (s : GameState) : Option GameState := do
  let start := { s with turn := s.turn + 2, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
  let (queued, _) ← (advance 64 start []).toOption
  settle none 25 queued

private def count (s : GameState) (aura : ObjId) : Option Nat :=
  (s.obj? aura).map (·.counterCount FabCards.SUP.suspenseCounter)

private def attackAfter (s : GameState) (bonus : Nat) : Option Bool := do
  let (s, id) ← placeInHand s payer attack
  let active ← runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← active.combat.bind CombatChain.activeLink?
  return linkAttackPower active link == (attack.front.power.getD 0).toNat + bonus &&
    !(active.activeEffects.any fun eff => match eff.target with | .nextAttack _ => true | _ => false)

private def power (card : CardDef) (bonus : Nat) : Option Bool := do
  let (opened, aura) ← playAura (board card) card
  let first ← laterTurn opened
  let last ← laterTurn first
  let powerCorrect ← attackAfter last bonus
  return count opened aura == some 2 && count first aura == some 1 &&
    (last.locate aura).isNone && (last.zone (.player payer .graveyard)).length == 1 && powerCorrect

#guard [(FabCards.SUP.SUP_195_R, 6), (FabCards.SUP.SUP_196_Y, 5), (FabCards.SUP.SUP_197_B, 4),
  (FabCards.SUP.SUP_201_R, 5), (FabCards.SUP.SUP_202_Y, 4), (FabCards.SUP.SUP_203_B, 3),
  (FabCards.SUP.SUP_204_R, 4), (FabCards.SUP.SUP_205_Y, 3), (FabCards.SUP.SUP_206_B, 2)].all
  fun (card, n) => power card n == some true

private def draws : Option Bool := do
  let card := FabCards.SUP.SUP_171_R
  let (s, _) ← placeCard (board card) payer .deck spare
  let (s, _) ← placeCard s payer .deck attack
  let (opened, aura) ← playAura s card
  let first ← laterTurn opened
  let last ← laterTurn first
  return (opened.zone (.player payer .hand)).length == 1 && (first.zone (.player payer .hand)).length == 1 &&
    (last.zone (.player payer .hand)).length == 2 && (last.locate aura).isNone

#guard draws == some true

private def intimidateOnEntry : Option Bool := do
  let card := FabCards.SUP.SUP_074_R
  let (s, _) ← placeInHand (board card) opponent spare
  let (opened, _) ← playAura s card (some opponent)
  let [banished] ← some (opened.zone (.player opponent .banished)) | none
  let first ← laterTurn opened
  let last ← laterTurn first
  let bonus ← attackAfter last 4
  return (opened.obj? banished).any (·.faceDown) && bonus

#guard intimidateOnEntry == some true

private def lifeOnDeparture : Option Bool := do
  let card := FabCards.SUP.SUP_175_R
  let (opened, _) ← playAura (board card) card
  let first ← laterTurn opened
  let last ← laterTurn first
  return opened.lifeOf payer == 20 && first.lifeOf payer == 20 && last.lifeOf payer == 23

#guard lifeOnDeparture == some true

private def story (card : CardDef) (defending : Bool) (choice : Nat) : Option Bool := do
  let suspense := FabCards.SUP.SUP_175_R
  let controller := if defending then opponent else payer
  let other := if defending then payer else opponent
  let initial := if choice == 1 then 1 else 2
  let s := board card
  let s := { s with cards := ⟨[card, attack, suspense, spare]⟩ }
  let (s, aura) ← placeCard s controller .permanent suspense
  let (s, unrelated) ← placeCard s controller .permanent spare
  let (s, rival) ← placeCard s other .permanent suspense
  let s := updateSingleObject s aura (·.addCounterVal FabCards.SUP.suspenseCounter initial)
  let s := updateSingleObject s rival (·.addCounterVal FabCards.SUP.suspenseCounter 2)
  let (s, played) ← placeInHand s payer (if defending then attack else card)
  let opened ← runActions s (⟨.player payer, .playCard played⟩ :: passBoth)
  let triggered ← if defending then do
      let (s, blocker) ← placeInHand opened opponent card
      runActions s (passBoth ++ [⟨.player opponent, .defendCard blocker⟩, ⟨.player opponent, .defendDone⟩])
    else some opened
  let modes ← resolveSingleTrigger triggered
  let selected ← runActions modes [⟨.player controller, .pickMode choice⟩]
  let done ← if choice == 2 then some selected
    else runActions selected [⟨.player controller, .pickMode 0⟩]
  let result ← settle none 20 done
  return card.wfBool && count result rival == some 2 && count result unrelated == some 0 &&
    if choice == 1 then (result.locate aura).isNone && result.lifeOf controller == 23
    else count result aura == some (if choice == 0 then 3 else 2)

#guard [FabCards.SUP.SUP_181_R, FabCards.SUP.SUP_182_Y, FabCards.SUP.SUP_183_B].all fun card =>
  [false, true].all fun defending => [0, 1, 2].all fun choice => story card defending choice == some true

private def toBeContinued (selected : Nat) : Option Bool := do
  let card := FabCards.SUP.SUP_208_B
  let alreadyDamaged := (applyDamageWithPrevention (board card) payer .physical 2).1
  let (s, first) ← placeInHand alreadyDamaged payer card
  let one ← runActions s (⟨.player payer, .playCard first⟩ :: passBoth)
  let (s, second) ← placeInHand one payer card
  let two ← runActions s (⟨.player payer, .playCard second⟩ :: passBoth)
  let effects := (activeDamageReplacements two payer .arcane).filter fun effect =>
    effect.action == .firstDamagePrevent 1
  let chosen ← effects[selected]?
  let frame ← damagePreventionFrame? two payer .arcane 1
  let (choice, _) ← (advance 64 { two with pending := frame :: two.pending } []).toOption
  let used ← runActions choice [⟨.player payer, .pickReplacement (some chosen.id)⟩]
  let (spent, _) := applyDamageWithPrevention used payer .physical 1
  let (unshielded, _) := applyDamageWithPrevention spent payer .arcane 2
  let (nextTurn, _) ← microStep { unshielded with pending := [.endTurnCleanup payer] }
  return card.wfBool && effects.length == 2 && used.lifeOf payer == 18 &&
    used.firstDamagePreventionsThisTurn == [chosen.source] &&
    spent.lifeOf payer == 18 && spent.firstDamagePreventionsThisTurn.length == 2 &&
    unshielded.lifeOf payer == 16 && nextTurn.firstDamagePreventionsThisTurn.isEmpty &&
    (activeDamageReplacements nextTurn payer).countP (·.action == .firstDamagePrevent 1) == 2

#guard [0, 1].all fun selected => toBeContinued selected == some true

private def firstAttackBonus (playMidLink : Bool) : Option Bool := do
  let card := FabCards.SUP.SUP_207_B
  let weapon : CardDef :=
    { id := ⟨"suspense-first-fixture-weapon"⟩
      front := { name := "Fixture sword", types := [.weapon], subtypes := [.sword, .oneHanded]
                 power := some 2, abilities := [FabCards.WTR.weaponAttackAbility 0] } }
  let s := { board card with cards := ⟨[card, weapon, attack]⟩ }
  let s := s.setPool payer { resources := 6, actionPoints := 3 }
  let (s, blade) ← placeCard s payer .weapon weapon
  let (s, nextCard) ← placeInHand s payer attack
  let (s, spell) ← placeInHand s payer card
  let play := fun state => runActions state (⟨.player payer, .playCard spell⟩ :: passBoth)
  let ready ← if playMidLink then some s else play s
  let first ← runActions ready (⟨.player payer, .attackWeapon blade⟩ :: passBoth)
  let boosted ← if playMidLink then play first else some first
  let firstLink ← boosted.combat.bind CombatChain.activeLink?
  let damage ← runActions boosted (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth ++ passBoth)
  let second ← runActions damage (⟨.player payer, .playCard nextCard⟩ :: passBoth)
  let secondLink ← second.combat.bind CombatChain.activeLink?
  return card.wfBool && linkAttackPower boosted firstLink == 3 && damage.lifeOf opponent == 17 &&
    linkAttackPower second secondLink == (attack.front.power.getD 0).toNat

#guard [true, false].all fun midLink => firstAttackBonus midLink == some true

private def costing (printed factor : Nat) : CardDef :=
  { id := ⟨"suspense-first-cost-" ++ toString printed ++ "-" ++ toString factor⟩
    front := { name := "Fixture instant", types := [.instant], cost := some { resources := printed }
               xCostFactor := factor } }

private def firstCostDiscount (playAuraLate : Bool) : Option Bool := do
  let card := FabCards.SUP.SUP_209_B
  let paid := costing 1 0
  let free := costing 0 0
  let s := { board card with cards := ⟨[card, paid, free]⟩ }
  let (s, first) ← placeInHand s payer paid
  let (s, second) ← placeInHand s payer paid
  let (s, zero) ← placeInHand s payer free
  let play (state : GameState) (id : ObjId) := runActions state (⟨.player payer, .playCard id⟩ :: passBoth)
  let (ready, installed) ← if playAuraLate then do
      let firstPayment ← play s first
      playAura firstPayment card
    else playAura s card
  let afterZero ← play ready zero
  let afterFirst ← if playAuraLate then some afterZero else play afterZero first
  let afterSecond ← play afterFirst second
  return card.wfBool && count afterSecond installed == some 2 &&
    (afterFirst.poolOf payer).resources == (if playAuraLate then 9 else 10) &&
    (afterSecond.poolOf payer).resources == (if playAuraLate then 8 else 9) &&
    (afterSecond.cardPlaysThisTurn.countP (fun play => play.player == payer && play.baseResourceCost == 1)) == 2

#guard [true, false].all fun late => firstCostDiscount late == some true

private def firstVariableCostDiscount : Option Bool := do
  let card := FabCards.SUP.SUP_209_B
  let variableCard := costing 0 1
  let s := { board card with cards := ⟨[card, variableCard]⟩ }
  let (ready, _) ← playAura (s.setPool payer { actionPoints := 1 }) card
  let (s, hand) ← placeInHand ready payer variableCard
  let declared ← runActions s [⟨.player payer, .playCard hand⟩]
  let one : Action := ⟨.player payer, .pickVariableResources (some 1)⟩
  let two : Action := ⟨.player payer, .pickVariableResources (some 2)⟩
  let used ← runActions declared [one]
  return (legalActions declared).contains one && !(legalActions declared).contains two &&
    (used.poolOf payer).resources == 0 &&
    (used.cardPlaysThisTurn.head?).any (·.baseResourceCost == 1)

#guard firstVariableCostDiscount == some true

private def counterDefense (gear : CardDef) (zone : ZoneKind) (choice : Option Bool) : Option Bool := do
  let suspense := FabCards.SUP.SUP_175_R
  let s := { board gear with cards := ⟨[gear, attack, suspense, spare]⟩ }
  let (s, armor) ← placeCard s opponent zone gear
  let (s, ownAura) ← placeCard s opponent .permanent suspense
  let (s, rivalAura) ← placeCard s payer .permanent suspense
  let (s, nonAura) ← placeCard s opponent .permanent spare
  let s := updateSingleObject s rivalAura (·.addCounterVal FabCards.SUP.suspenseCounter 2)
  let s := updateSingleObject s nonAura (·.addCounterVal FabCards.SUP.suspenseCounter 1)
  let s := if choice.isSome then updateSingleObject s ownAura (·.addCounterVal FabCards.SUP.suspenseCounter 1) else s
  let (s, card) ← placeInHand s payer attack
  let opened ← runActions s (⟨.player payer, .playCard card⟩ :: passBoth ++ passBoth)
  let blocking ← runActions opened [⟨.player opponent, .defendCard armor⟩, ⟨.player opponent, .defendDone⟩]
  let offered ← resolveSingleTrigger blocking
  let result ← match choice with
    | none => some offered
    | some pay => do
      let .chooseModal chooser _ _ _ modes _ :: _ := offered.pending | none
      if chooser != opponent || modes.length != 2 then none else
        runActions offered [⟨.player opponent, .pickMode (if pay then 0 else 1)⟩]
  let resolved ← settle none 20 result
  let link ← resolved.combat.bind CombatChain.activeLink?
  let paid := choice == some true
  let chest := zone == .chest
  return gear.wfBool && count resolved rivalAura == some 2 && count resolved nonAura == some 1 &&
    (resolved.locate ownAura).isNone == paid && resolved.lifeOf opponent == (if paid then 23 else 20) &&
    (resolved.poolOf opponent).resources == (if paid && chest then 2 else 0) &&
    linkTotalDefense resolved link == (gear.front.defense.getD 0).toNat + (if paid && !chest then 2 else 0)

#guard [none, some true, some false].all fun choice =>
  counterDefense FabCards.SUP.SUP_273 .chest choice == some true &&
  counterDefense FabCards.SUP.SUP_274 .arms choice == some true

end FabTest.SuspenseSimulations
