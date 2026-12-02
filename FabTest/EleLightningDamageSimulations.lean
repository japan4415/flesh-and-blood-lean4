module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Lightning damage after an eligible hit -/

namespace FabTest.EleLightningDamageSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 6, actionPoints := 4 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def attack (name : String) (power : Int) (resources : Nat := 0) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 2,
               cost := some { resources, actionPoints := 1 }, supertypes := [.talent .lightning] } }

private def deal (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def close (state : GameState) : Option GameState :=
  runActions state (passBoth ++ passBoth)

private def triggerDamage (state : GameState) : Option (GameState × List Event) := do
  if state.pendingTriggers.isEmpty then return (state, []) else
    let choose := state.pendingTriggers.map fun t => Action.mk (.player payer) (.pickTrigger t.id)
    let stacked ← runActions state (⟨.player payer, .pickTriggerStart payer⟩ :: choose)
    (List.replicate state.pendingTriggers.length passBoth).flatten.foldlM (fun (s, e) action => do
      let (next, events) ← (step 64 s action).toOption
      some (next, e ++ events)) (stacked, [])

-- ELE173 and ELE198–ELE200 survive a weapon hit and a blocked action.
-- Two activations of the equipment create two distinct reward events.
private def nextHit (amount : Nat) (equipment arsenal expires : Bool) : Option Bool := do
  let charms ← FabCards.throughEleDB.find? ⟨"ELE_173"⟩
  let spell ← FabCards.throughEleDB.find? ⟨if amount == 3 then "ELE_198_R" else
    if amount == 2 then "ELE_199_Y" else "ELE_200_B"⟩
  let weapon : CardDef :=
    { id := ⟨"simulation-lightning-excluded-weapon-hit"⟩
      front := { name := "Test weapon excluded from attack-card hit", types := [.weapon], subtypes := [.oneHanded],
                 power := some 2, abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let card := attack "Test attack action qualifying for reward" 3
  let baseBlock := attack "Test full defense before qualifying hit" 0
  let blocker := { baseBlock with front := { baseBlock.front with defense := some 6 } }
  let (armed, blade) ← placeCard (board [charms, spell, weapon, card, blocker]) payer .weapon weapon
  let (equipped, gear) ← placeCard armed payer .arms charms
  let (holding, source) ← placeCard equipped payer (if arsenal then .arsenal else .hand) spell
  let (withFirst, first) ← placeInHand holding payer card
  let (withSecond, second) ← placeInHand withFirst payer card
  let (withThird, third) ← placeInHand withSecond payer card
  let (withBlock, wall) ← placeInHand withThird opponent blocker
  let (ready, top) ← placeCard withBlock payer .deck blocker
  let activation : Action := ⟨.player payer, .activateAbility gear 0 none⟩
  let paid ← if equipment then runActions ready ((activation :: passBoth) ++ (activation :: passBoth))
    else runActions ready (play source :: passBoth)
  let count := if equipment then 2 else 1
  let value := if equipment then 1 else amount
  let swing ← runActions paid (⟨.player payer, .attackWeapon blade⟩ :: (passBoth ++ passBoth))
  let swingHit ← deal swing
  let towardsFirst ← close swingHit
  let defending ← runActions towardsFirst (play first :: (passBoth ++ passBoth))
  let blocked ← runActions defending [⟨.player opponent, .defendCard wall⟩]
  let stopped ← deal blocked
  let afterBlock ← close stopped
  let clean := if expires then { afterBlock.finishTurnEffects with turn := afterBlock.turn + 1 } else afterBlock
  let incoming ← runActions clean (play second :: (passBoth ++ passBoth))
  let landed ← deal incoming
  let live ← (landed.combat.bind CombatChain.activeLink?).bind (·.attack)
  let (rewarded, es) ← triggerDamage landed
  let afterHit ← close rewarded
  let more ← runActions afterHit (play third :: (passBoth ++ passBoth))
  let done ← deal more
  let separate := es.filterMap fun
    | .damageDealt player .physical amount => if player == opponent then some amount else none
    | _ => none
  return charms.status == .full && spell.status == .full &&
    (paid.poolOf payer).resources == (if equipment then 2 else 5) &&
    (paid.locate top).isNone == (!equipment && arsenal) && swingHit.lifeOf opponent == 28 &&
    swingHit.delayedTriggers.length == count && stopped.delayedTriggers.length == count &&
    stopped.lifeOf opponent == 28 && landed.pendingTriggers.length == (if expires then 0 else count) &&
    landed.pendingTriggers.all (fun trigger => trigger.damageOrigin == some (payer, live) && trigger.source != live) &&
    separate == (if expires then [] else List.replicate count value) && done.pendingTriggers.isEmpty &&
    done.lifeOf opponent == 22 - (if expires then 0 else Int.ofNat (count * value))

#guard [3, 2, 1].all fun amount => [true, false].all fun arsenal => [true, false].all fun expired =>
  nextHit amount false arsenal expired == some true
#guard [true, false].all fun expired => nextHit 1 true false expired == some true

-- Electrify cast during the other player's turn attributes the additional damage
-- to their attacking card, including abilities that observe that card dealing damage.
private def opposingElectrify : Option Bool := do
  let spell ← FabCards.throughEleDB.find? ⟨"ELE_198_R"⟩
  let strike := attack "Test opposing Electrify damage source" 3
  let strike := { strike with front := { strike.front with abilities := [
    .triggered (.onDealDamage 1 true) false none none { body := .prim (.gainLife .controller (.const 1)) } ] } }
  let ready := (board [spell, strike]).setPool opponent { actionPoints := 1 }
  let active := { ready with active := some opponent }
  let (holding, card) ← placeInHand active payer spell
  let (armed, strikeId) ← placeInHand holding opponent strike
  let granted := applyChainLinkMod armed payer card [] (.player .controller)
    (.nextCardAsInstant .any) .thisTurn
  let prepared ← runActions granted (⟨.player payer, .playCard card true⟩ :: passBoth)
  let rival := passBoth.reverse
  let defending ← runActions prepared (⟨.player opponent, .playCard strikeId⟩ :: (rival ++ rival))
  let damage ← runActions defending (⟨.player payer, .defendDone⟩ :: (rival ++ rival))
  let link ← damage.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let bonus ← damage.pendingTriggers.find? (·.controller == payer)
  let observed ← damage.pendingTriggers.find? (·.controller == opponent)
  let stacked ← runActions damage [
    ⟨.player opponent, .pickTriggerStart opponent⟩, ⟨.player opponent, .pickTrigger observed.id⟩,
    ⟨.player payer, .pickTrigger bonus.id⟩ ]
  let rewarded ← runActions stacked rival
  let [again] ← some rewarded.pendingTriggers | none
  return bonus.source != id && bonus.damageOrigin == some (opponent, id) &&
    observed.source == id && again.source == id && again.controller == opponent &&
    rewarded.lifeOf payer == 24 && rewarded.lifeOf opponent == 30 && link.damageDealt == 3

#guard opposingElectrify == some true

-- ELE195–ELE197 pay for the on-hit ability only while the attack is
-- an arena object, and record the once-per-turn activation on that source.
private def shockStriker (cardId : String) (power : Int) (accept hits : Bool) : Option Bool := do
  let base := attack "Test Lightning attack with a paid ability" power 1
  let card ← FabCards.throughEleDB.find? ⟨cardId⟩
  let wall := { base with id := ⟨"simulation-shock-striker-full-block"⟩
                          front := { base.front with defense := some 9 } }
  let (held, source) ← placeInHand (board [card, wall]) payer card
  let (ready, block) ← placeInHand held opponent wall
  let paid ← runActions ready [play source]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let activate (source : ObjId) : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let armed ← if accept then runActions attacking (activate live :: passBoth) else some attacking
  let defending ← runActions armed passBoth
  let prepared ← if hits then some defending else runActions defending [⟨.player opponent, .defendCard block⟩]
  let landed ← deal prepared
  let (finished, es) ← triggerDamage landed
  return !(legalActions ready).contains (activate source) &&
    (legalActions attacking).contains (activate live) &&
    (legalActions armed).contains (activate live) == !accept &&
    armed.activatedThisTurn.contains (live, 0) == accept &&
    (armed.poolOf payer).resources == (if accept then 3 else 5) &&
    landed.pendingTriggers.length == (if accept && hits then 1 else 0) &&
    es.contains (.damageDealt opponent .physical 1) == (accept && hits) &&
    finished.lifeOf opponent == (if hits then 30 - power - (if accept then 1 else 0) else 30)

#guard [("ELE_195_R", 5), ("ELE_196_Y", 4), ("ELE_197_B", 3)].all fun (id, power) =>
  [true, false].all fun accept => [true, false].all fun hits => shockStriker id power accept hits == some true

-- ELE173 can trade the equipment for up to two points of prevention from
-- one arcane event, with no shield left for the next one.
private def spellvoid (amount : Nat) (accept : Bool) : Option Bool := do
  let charms ← FabCards.throughEleDB.find? ⟨"ELE_173"⟩
  let (equipped, source) ← placeCard (board [charms]) payer .arms charms
  let propose (state : GameState) (kind : DamageKind) (damage : Nat) : Option GameState := do
    let (damaged, _, frames) := execPrim state opponent ⟨0⟩ [] (.dealDamage kind (.seated payer) (.const damage))
    ((advance 64 { damaged with pending := frames ++ state.pending } []).toOption).map Prod.fst
  let prevention ← propose equipped .arcane amount
  let .chooseReplacement player .prevention [choice] true :: _ := prevention.pending | none
  let used ← runActions prevention [⟨.player payer, .pickReplacement (if accept then some choice else none)⟩]
  let second ← propose used .arcane 1
  let finished ← if accept then some second else runActions second [⟨.player payer, .pickReplacement none⟩]
  let hidden := updateSingleObject equipped source (fun card => { card with faceDown := true })
  let withHidden ← propose hidden .arcane 1
  let physical ← propose equipped .physical 1
  let loss := if accept then amount - 2 else amount
  return player == payer && (used.locate source).isNone == accept &&
    used.lifeOf payer == 30 - Int.ofNat loss && finished.lifeOf payer == 29 - Int.ofNat loss &&
    withHidden.lifeOf payer == 29 && physical.lifeOf payer == 29 &&
    (finished.poolOf payer).resources == 6

#guard [1, 3].all fun amount => [true, false].all fun accept => spellvoid amount accept == some true

end FabTest.EleLightningDamageSimulations
