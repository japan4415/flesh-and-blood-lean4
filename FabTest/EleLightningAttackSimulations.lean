module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Lightning attack values and targets -/

namespace FabTest.EleLightningAttackSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def strike (name : String) (power defense : Int) (cost pitch : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense,
               cost := some { resources := cost, actionPoints := 1 }, pitch := some pitch,
               supertypes := [.talent .lightning] } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def begin (state : GameState) (card : ObjId) : Option GameState :=
  runActions state (play card :: (passBoth ++ passBoth))

-- ELE183–ELE185 can target an attack action being used to defend.
-- Cost and identity are checked again when the instant resolves.
private def press (bonus : Int) (defender cheap moves : Bool) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-lightning-press-target-power"⟩
      front := { name := "Test low-cost attack action target", types := [.instant], supertypes := [.talent .lightning],
                 cost := some {} } }
  let cost := if cheap then 1 else 2
  let attacking := strike "Test attack action on active chain" 6 2 (if defender then 2 else cost) 1
  let defending := strike "Test attack action defending on chain" 3 2 (if defender then cost else 2) 2
  let (held, source) ← placeInHand (board [spell, attacking, defending]) payer attacking
  let (withSpell, id) ← placeInHand held payer spell
  let (withBlock, wall) ← placeInHand withSpell opponent defending
  let (ready, spare) ← placeInHand withBlock opponent defending
  let before ← begin ready source
  let blocked ← runActions before [⟨.player opponent, .defendCard wall⟩]
  let react ← runActions blocked (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← react.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let [blocking] ← some link.defending | none
  let target := if defender then blocking else live
  let filter := { CardFilter.attackAction with maxCost := some 1 }
  let eligible (state : GameState) (obj : ObjId) :=
    state.locate obj == some .combatChain && (state.objectFace? obj).any (cardFaceMatches filter)
  if !cheap then return !eligible react target && !eligible react spare else
    let paid ← runActions react [play id]
    let [layer] ← some (paid.zone .stack) | none
    let responding ← runActions paid [⟨.player payer, .pass⟩]
    let interrupted ← if moves then (moveObj responding target (.player payer .banished) .top false).map Prod.fst
      else some responding
    let (resolved, _) ← (step 64 interrupted ⟨.player opponent, .pass⟩).toOption
    let time := resolved.nextTimestamp
    let raised : ContinuousEffect :=
      { id := time, source := layer, controller := payer, target := .obj target,
        op := .addPower bonus, duration := .thisChainLink, timestamp := ⟨time⟩ }
    let gains := eligible resolved target
    let boosted := if gains then
      { resolved with activeEffects := resolved.activeEffects ++ [raised], nextTimestamp := time + 1 } else resolved
    let base := if defender then 3 else 6
    return gains == !moves && !eligible react spare && eligible react target &&
      (paid.poolOf payer).resources == (react.poolOf payer).resources &&
      objEffectivePower boosted target == (if moves then none else some (base + bonus)) &&
      (if !moves then linkAttackPower boosted link == (if defender then 6 else (6 + bonus).toNat) else true) &&
      (if !moves then linkTotalDefense boosted link == 2 else true)

#guard [3, 2, 1].all fun bonus => [true, false].all fun defender => [true, false].all fun cheap =>
  [true, false].all fun moves => press bonus defender cheap moves == some true

-- ELE189–ELE191 gain Go Again only when played from arsenal.
private def surge (power : Int) (pitch : Nat) (arsenal : Bool) : Option Bool := do
  let base := strike "Test origin-dependent Lightning attack" power 2 0 pitch
  let body : Effect :=
    .ifThen .playedFromArsenal (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) .nop
  let card := { base with front := { base.front with playEffect := some { body } } }
  let zone := if arsenal then ZoneKind.arsenal else .hand
  let (ready, source) ← placeCard (board [card]) payer zone card
  let defending ← begin ready source
  let link ← defending.combat.bind CombatChain.activeLink?
  let finished ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))
  return link.playedFromArsenal == arsenal && linkHasKeyword defending link .goAgain == arsenal &&
    linkAttackPower defending link == power.toNat && finished.lifeOf opponent == 30 - power &&
    (finished.poolOf payer).actionPoints == (if arsenal then 1 else 0) &&
    (finished.poolOf payer).resources == 4

#guard [(4, 1), (3, 2), (2, 3)].all fun (power, pitch) => [true, false].all fun arsenal =>
  surge power pitch arsenal == some true

-- ELE192–ELE194 exercise the printed pitch, attack and defense values.
private def claws (power : Int) (pitch : Nat) : Option Bool := do
  let card := strike "Test Lightning vanilla attack" power 3 1 pitch
  let (held, source) ← placeInHand ((board [card]).setPool payer { actionPoints := 1 }) payer card
  let (withPitch, resource) ← placeInHand held payer card
  let (ready, block) ← placeInHand withPitch opponent card
  let paying ← runActions ready [play source]
  let (paid, events) ← (step 64 paying ⟨.player payer, .pitchCard resource⟩).toOption
  let [pitched] ← some (paid.zone (.player payer .pitch)) | none
  let incoming ← runActions paid (passBoth ++ passBoth)
  let defended ← runActions incoming [⟨.player opponent, .defendCard block⟩]
  let hit ← runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let link ← hit.combat.bind CombatChain.activeLink?
  return events.contains (.pitched payer pitched pitch 0) && (paid.poolOf payer).resources == pitch - 1 &&
    linkAttackPower hit link == power.toNat && linkTotalDefense hit link == 3 &&
    hit.lifeOf opponent == 33 - power && link.hit == (power > 3)

#guard [(5, 1), (4, 2), (3, 3)].all fun (power, pitch) => claws power pitch == some true

end FabTest.EleLightningAttackSimulations
