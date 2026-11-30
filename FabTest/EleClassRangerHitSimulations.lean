module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Ranger hit effects and delayed end-phase cleanup -/

namespace FabTest.EleClassRangerHitSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def bow : CardDef :=
  { id := ⟨"simulation-ranger-delayed-hit-bow"⟩
    front := { name := "Test Ranger bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def attack (name : String) (power defense : Int) (arrow : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if arrow then [.attack, .arrow] else [.attack],
               power := some power, defense := some defense, cost := some { actionPoints := 1 } } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def hitTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- ELE215 checks the delayed effect against the defending hero's next
-- end phase, using their live hand and arsenal at that point.
private def seek (hits : Bool) : Option Bool := do
  let arrows : CardFilter := { subtypes := [.arrow] }
  let body := Effect.seqL [
    .grant (.nextAttack arrows) (.addPower (.const 3)) .thisTurn,
    .grant (.nextAttack arrows) (.grantTrigger .onHit none .nop) .thisTurn ]
  let action : CardDef :=
    { id := ⟨"simulation-ranger-arrow-hit-delayed-discard"⟩
      front := { name := "Test action setting up later discard", types := [.action], keywords := [.goAgain],
                 cost := some { actionPoints := 1 }, defense := some 2, playEffect := some { body } } }
  let arrow := attack "Test arrow carrying delayed effect" 2 2 true
  let marker := attack "Test cards moved at later end phase" 1 8 false
  let (armed, _) ← placeCard (board [action, arrow, marker, bow]) payer .weapon bow
  let (held, id) ← placeInHand armed payer action
  let (loaded, source) ← placeCard held payer .arsenal arrow
  let (withWall, wall) ← placeInHand loaded opponent marker
  let (ready, ownCard) ← placeInHand withWall payer marker
  let resolved ← runActions ready (play id :: passBoth)
  let defending ← runActions resolved (play source :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let guarded ← if hits then some defending else runActions defending [⟨.player opponent, .defendCard wall⟩]
  let dealt ← damage guarded
  let actual ← dealt.combat.bind CombatChain.activeLink?
  let scheduled := actual.hit && dealt.pendingTriggers.length == 1
  let observed ← if scheduled then hitTrigger dealt else some dealt
  let closed ← runActions observed (passBoth ++ passBoth)
  let (newHand, later) ← placeInHand closed opponent marker
  let (withArsenal, stored) ← placeCard newHand opponent .arsenal marker
  let ownEnd := beginEndPhase withArsenal payer []
  let nextTurn := { withArsenal with active := some opponent, turn := withArsenal.turn + 1 }
  let opEnd := beginEndPhase nextTurn opponent []
  let pending : PendingTrigger :=
    { id := opEnd.nextTimestamp, source := live, controller := payer, sourceLki := link.attackLki,
      effect := .seqL [
        .prim (.discardChoice (.seated opponent) .any (.const ((opEnd.zone (.player opponent .hand)).length))),
        .prim (.destroyArsenal (.seated opponent)) ] }
  let changed := if scheduled then
    let queued := queueCardTriggers opEnd [(pending, false)]
    { queued with pending := [.flushTriggers, .resolveStack] }
    else { opEnd with pending := [] }
  let (rest, _) ← (advance 64 changed []).toOption
  let finished ← if scheduled then do
    let [choice] ← some rest.pendingTriggers | none
    runActions rest [⟨.player opponent, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger choice.id⟩]
    else some rest
  return linkAttackPower defending link == 5 && scheduled == hits &&
    ownEnd.pendingTriggers.isEmpty && ownEnd.locate later == some (.player opponent .hand) &&
    (finished.locate later).isNone == hits && (finished.locate stored).isNone == hits &&
    finished.locate ownCard == some (.player payer .hand) &&
    (finished.zone (.player opponent .hand)).length == (if hits then 0 else 1) &&
    dealt.lifeOf opponent == (if hits then 25 else 30)

#guard [true, false].all fun hits => seek hits == some true

-- ELE216–ELE218 require a live increase over base power. The reward is
-- a normal reload and is unavailable if another card remains in arsenal.
private def bolt (power : Int) (boosted hits crowded take : Bool) : Option Bool := do
  let arrow := attack "Test arrow comparing with base power" power 3 true
  let marker := attack "Test card to reload" 1 8 false
  let (armed, _) ← placeCard (board [arrow, marker, bow]) payer .weapon bow
  let (holding, next) ← placeInHand armed payer marker
  let (withWall, wall) ← placeInHand holding opponent marker
  let stocked ← if crowded then (placeCard withWall payer .arsenal marker).map Prod.fst else some withWall
  let (ready, source) ← placeCard stocked payer .arsenal arrow
  let attacking ← runActions ready (play source :: passBoth)
  let first ← attacking.combat.bind CombatChain.activeLink?
  let live ← first.attack
  let raised := if boosted then applyChainLinkMod attacking payer live [] .self_ (.addPower (.const 1)) .thisChainLink
    else attacking
  let withPower ← raised.combat.bind CombatChain.activeLink?
  let obtains := linkAttackPower raised withPower > (withPower.attackLki.power.getD 0).toNat
  let rewarded := if obtains then
      let grant := applyChainLinkMod raised payer live [] .self_ (.grantKeyword .goAgain) .thisChainLink
      applyChainLinkMod grant payer live [] .self_ (.grantTrigger .onHit none (.prim (.reload .controller))) .thisChainLink
    else raised
  let defending ← runActions rewarded passBoth
  let current ← defending.combat.bind CombatChain.activeLink?
  let guarded ← if hits then some defending else runActions defending [⟨.player opponent, .defendCard wall⟩]
  let dealt ← damage guarded
  let deciding ← if obtains && hits then hitTrigger dealt else some dealt
  let hasPrompt := obtains && hits && !crowded
  let progressed ← if hasPrompt then
    runActions deciding [⟨.player payer, if take then .arsenalPut next else .arsenalSkip⟩] else some deciding
  let final ← runActions progressed (passBoth ++ passBoth)
  return obtains == boosted && linkHasKeyword defending current .goAgain == boosted &&
    dealt.pendingTriggers.length == (if obtains && hits then 1 else 0) &&
    (legalActions deciding).contains ⟨.player payer, .arsenalPut next⟩ == hasPrompt &&
    (final.zone (.player payer .arsenal)).length == (if crowded || (hasPrompt && take) then 1 else 0) &&
    (final.poolOf payer).actionPoints == (if boosted then 1 else 0)

#guard [4, 3, 2].all fun power => [true, false].all fun boosted => [true, false].all fun hits =>
  [true, false].all fun crowded => [true, false].all fun take => bolt power boosted hits crowded take == some true

end FabTest.EleClassRangerHitSimulations
