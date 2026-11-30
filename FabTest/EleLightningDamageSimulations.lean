module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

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

private def extra (amount : Nat) : Effect :=
  .prim (.dealDamage .physical (.seated opponent) (.const amount))

private def charms : CardDef :=
  { id := ⟨"simulation-lightning-hit-effect-arm-equipment"⟩
    front := { name := "Test Lightning hit reward equipment", types := [.equipment], subtypes := [.arms],
               keywords := [.spellvoid 2], defense := some 0,
               abilities := [.activated .instant false { resources := 2 } [] none false { body := .nop }] } }

-- ELE173 and ELE198–ELE200 survive a weapon hit and a blocked action.
-- Two activations of the equipment create two distinct reward events.
private def nextHit (amount : Nat) (equipment arsenal expires : Bool) : Option Bool := do
  let draw := Effect.ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop
  let spell : CardDef :=
    { id := ⟨"simulation-lightning-next-hit-action"⟩
      front := { name := "Test Lightning action for the next hit", types := [.action], keywords := [.goAgain],
                 cost := some { resources := 1, actionPoints := 1 }, defense := some 2, playEffect := some { body := draw } } }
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
  let layers := (List.range count).map fun index => {
    id := paid.nextTimestamp + index, controller := payer, source := if equipment then gear else source,
    watch := DelayedTriggerWatch.nextAttackActionHitThisTurn paid.turn, effect := extra value : DelayedTrigger }
  let prepared := { paid with delayedTriggers := layers, nextTimestamp := paid.nextTimestamp + count }
  let swing ← runActions prepared (⟨.player payer, .attackWeapon blade⟩ :: (passBoth ++ passBoth))
  let swingHit ← deal swing
  let towardsFirst ← close swingHit
  let defending ← runActions towardsFirst (play first :: (passBoth ++ passBoth))
  let blocked ← runActions defending [⟨.player opponent, .defendCard wall⟩]
  let stopped ← deal blocked
  let afterBlock ← close stopped
  let clean := if expires then { afterBlock.finishTurnEffects with turn := afterBlock.turn + 1 } else afterBlock
  let incoming ← runActions clean (play second :: (passBoth ++ passBoth))
  let landed ← deal incoming
  let (rewarded, es) ← triggerDamage landed
  let afterHit ← close rewarded
  let more ← runActions afterHit (play third :: (passBoth ++ passBoth))
  let done ← deal more
  let separate := es.filterMap fun
    | .damageDealt player .physical amount => if player == opponent then some amount else none
    | _ => none
  return (paid.poolOf payer).resources == (if equipment then 2 else 5) &&
    (paid.locate top).isNone == (!equipment && arsenal) && swingHit.lifeOf opponent == 28 &&
    swingHit.delayedTriggers.length == count && stopped.delayedTriggers.length == count &&
    stopped.lifeOf opponent == 28 && landed.pendingTriggers.length == (if expires then 0 else count) &&
    separate == (if expires then [] else List.replicate count value) && done.pendingTriggers.isEmpty &&
    done.lifeOf opponent == 22 - (if expires then 0 else Int.ofNat (count * value))

#guard [3, 2, 1].all fun amount => [true, false].all fun arsenal => [true, false].all fun expired =>
  nextHit amount false arsenal expired == some true
#guard [true, false].all fun expired => nextHit 1 true false expired == some true

-- ELE195–ELE197 pay for the on-hit ability only while the attack is
-- an arena object, and record the once-per-turn activation on that source.
private def shockStriker (power : Int) (accept hits : Bool) : Option Bool := do
  let effect := Effect.grant .self_ (.grantTrigger .onHit none (extra 1)) .thisChainLink
  let base := attack "Test Lightning attack with a paid ability" power 1
  let card := { base with front := { base.front with
    abilities := [.activated .instant true { resources := 2 } [] none false { body := effect }] } }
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

#guard [5, 4, 3].all fun power => [true, false].all fun accept => [true, false].all fun hits =>
  shockStriker power accept hits == some true

-- ELE173 can trade the equipment for up to two points of prevention from
-- one arcane event, with no shield left for the next one.
private def spellvoid (amount : Nat) (accept : Bool) : Option Bool := do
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
