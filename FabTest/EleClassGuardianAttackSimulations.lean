module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Guardian attacks and class-scoped grants -/

namespace FabTest.EleClassGuardianAttackSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 5, actionPoints := 3 }

private def attack (name : String) (power defense : Int) (cost : Nat := 0) (guardian : Bool := true) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense,
               cost := some { resources := cost, actionPoints := 1 },
               supertypes := if guardian then [.class_ .guardian] else [] } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def begin (state : GameState) (action : Action) : Option GameState :=
  runActions state (action :: (passBoth ++ passBoth))

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def close (state : GameState) : Option GameState :=
  runActions state (passBoth ++ passBoth)

private def trigger (state : GameState) : Option GameState := do
  let [only] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger only.id⟩] ++ passBoth)

-- ELE205 waits for a Guardian attack and applies to the attack card
-- or a weapon. A blocked attack still uses the grant but forces no discard.
private def tear (weapon hits : Bool) : Option Bool := do
  let guardian : CardFilter := { supertypes := [.class_ .guardian] }
  let effect := Effect.seqL [
    .grant (.nextAttack guardian) (.addPower (.const 1)) .thisTurn,
    .grant (.nextAttack guardian) (.grantKeyword .dominate) .thisTurn,
    .grant (.nextAttack guardian) (.grantTrigger .onHit none
      (.prim (.discardChoice .defendingHero .any (.const 2)))) .thisTurn ]
  let spell : CardDef :=
    { id := ⟨"simulation-guardian-next-attack-package"⟩
      front := { name := "Test Guardian setup with three grants", types := [.action], keywords := [.goAgain],
                 cost := some { resources := 3, actionPoints := 1 }, defense := some 3,
                 playEffect := some { body := effect } } }
  let sword : CardDef :=
    { id := ⟨"simulation-guardian-tear-weapon"⟩
      front := { name := "Test eligible Guardian weapon", types := [.weapon], subtypes := [.oneHanded],
                 supertypes := [.class_ .guardian], power := some 4,
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let skip := attack "Test non-Guardian attack" 2 2 0 false
  let eligible := attack "Test Guardian action attack" 4 2
  let wall := attack "Test full block taking no Guardian hit" 1 8 0 false
  let (armed, blade) ← placeCard (board [spell, sword, skip, eligible, wall]) payer .weapon sword
  let (held, id) ← placeInHand armed payer spell
  let (withSkip, outside) ← placeInHand held payer skip
  let (withAttack, inside) ← placeInHand withSkip payer eligible
  let (withNext, after) ← placeInHand withAttack payer eligible
  let (withWall, shield) ← placeInHand withNext opponent wall
  let (withFodder, a) ← placeInHand withWall opponent skip
  let (ready, b) ← placeInHand withFodder opponent skip
  let resolved ← runActions ready (play id :: passBoth)
  let ordinary ← begin resolved (play outside)
  let ordinaryLink ← ordinary.combat.bind CombatChain.activeLink?
  let passed ← damage ordinary >>= close
  let action := if weapon then (⟨.player payer, .attackWeapon blade⟩ : Action) else play inside
  let defending ← begin passed action
  let link ← defending.combat.bind CombatChain.activeLink?
  let selected ← if hits then some defending else runActions defending [⟨.player opponent, .defendCard shield⟩]
  let dealt ← damage selected
  let afterTrigger ← if hits then do
    let picking ← trigger dealt
    runActions picking [⟨.player opponent, .pickDiscardCard a⟩, ⟨.player opponent, .pickDiscardCard b⟩]
    else some dealt
  let left ← close afterTrigger
  let later ← begin left (play after)
  let plain ← later.combat.bind CombatChain.activeLink?
  return (resolved.poolOf payer).resources == 2 && linkAttackPower ordinary ordinaryLink == 2 &&
    !linkHasKeyword ordinary ordinaryLink .dominate && passed.activeEffects.length == 3 &&
    linkAttackPower defending link == 5 && linkHasKeyword defending link .dominate &&
    dealt.pendingTriggers.length == (if hits then 1 else 0) &&
    (afterTrigger.locate a).isNone == hits && (afterTrigger.locate b).isNone == hits &&
    dealt.lifeOf opponent == (if hits then 23 else 28) &&
    linkAttackPower later plain == 4 && !(linkHasKeyword later plain .dominate)

#guard [true, false].all fun weapon => [true, false].all fun hits => tear weapon hits == some true

private inductive AuraCase where
  | absent | token | owned | enemy
  deriving BEq

-- ELE206–ELE208 distinguish another controlled non-token aura from a
-- token or opposing aura, then grant the bonus on the next action phase.
private def embolden (cardId : String) (bonus : Int) (otherAura : AuraCase) : Option Bool := do
  let aura ← FabCards.throughEleDB.find? ⟨cardId⟩
  let marker : CardDef :=
    { id := ⟨"simulation-other-qualifying-aura"⟩
      front := { name := "Test other aura", types := if otherAura == .token then [.token] else [.action], subtypes := [.aura] } }
  let qualifying := attack "Test Guardian action receiving bonus" 2 2
  let plain := attack "Test action without Guardian class" 2 2 0 false
  let board := board [aura, marker, qualifying, plain]
  let initial ← if otherAura == .absent then some board else
    (placeCard board (if otherAura == .enemy then opponent else payer) .permanent marker).map Prod.fst
  let (held, id) ← placeInHand initial payer aura
  let (withPlain, outside) ← placeInHand held payer plain
  let (withAction, inside) ← placeInHand withPlain payer qualifying
  let (withLater, after) ← placeInHand withAction payer qualifying
  let (ready, drawCard) ← placeCard withLater payer .deck marker
  let entered ← runActions ready (play id :: passBoth)
  let source ← (entered.zone (.player payer .permanent)).head?
  let resolved ← trigger entered
  let starting := { resolved with
    active := some payer, turn := resolved.turn + 2, phase := .startPhase, pending := [.actionPhaseStart payer] }
  let (commencing, _) ← (advance 64 starting []).toOption
  let prepared ← trigger commencing
  let observe (state : GameState) (id : ObjId) : Option (GameState × Nat) := do
    let attacking ← begin state (play id)
    let link ← attacking.combat.bind CombatChain.activeLink?
    let done ← damage attacking >>= close
    return (done, linkAttackPower attacking link)
  let (stillPending, first) ← observe prepared outside
  let (consumed, second) ← observe stillPending inside
  let (finished, third) ← observe consumed after
  return (resolved.poolOf payer).resources == 1 && (resolved.locate drawCard).isNone == (otherAura == .owned) &&
    (prepared.locate source).isNone && stillPending.activeEffects.length == 1 &&
    first == 2 && second == (2 + bonus).toNat && third == 2 &&
    finished.lifeOf opponent == 24 - bonus

#guard [("ELE_206_R", 5), ("ELE_207_Y", 4), ("ELE_208_B", 3)].all fun (id, bonus) =>
  [.absent, .token, .owned, .enemy].all fun aura => embolden id bonus aura == some true

-- ELE209–ELE211 compare the live power with the base attack value.
-- An elevated attack has both effects; only a successful hit discards.
private def thump (cardId : String) (power delta : Int) (hit : Bool) : Option Bool := do
  let card ← FabCards.throughEleDB.find? ⟨cardId⟩
  let block := attack "Test on-hit guard" 1 (if hit then 1 else 12) 0 false
  let spare := attack "Test later discard or additional defender" 1 1 0 false
  let (held, source) ← placeInHand (board [card, block, spare]) payer card
  let (withShield, shield) ← placeInHand held opponent block
  let (ready, discard) ← placeInHand withShield opponent spare
  let attacking ← runActions ready (play source :: passBoth)
  let first ← attacking.combat.bind CombatChain.activeLink?
  let live ← first.attack
  let changed := applyChainLinkMod attacking payer live [] .self_ (.addPower (.const delta)) .thisChainLink
  let link ← changed.combat.bind CombatChain.activeLink?
  let improved := linkAttackPower changed link > (link.attackLki.power.getD 0).toNat
  let defending ← runActions changed passBoth
  let current ← defending.combat.bind CombatChain.activeLink?
  let guarded ← runActions defending [⟨.player opponent, .defendCard shield⟩]
  let done ← damage guarded
  let resolved ← if improved && hit then trigger done else some done
  return !linkHasKeyword attacking first .dominate && improved == (delta > 0) &&
    linkHasKeyword defending current .dominate == improved &&
    (legalActions guarded).contains ⟨.player opponent, .defendCard discard⟩ == !improved &&
    (resolved.locate discard).isNone == (improved && hit) &&
    done.lifeOf opponent == (if hit then 31 - power - delta else 30) &&
    (resolved.poolOf payer).resources == 1

#guard [("ELE_209_R", 6), ("ELE_210_Y", 5), ("ELE_211_B", 4)].all fun (id, power) =>
  [2, 0, -1].all fun delta => [true, false].all fun hit => thump id power delta hit == some true

-- Dominate acquired later restricts the next defense without removing earlier defenders.
private def thumpAfterBlocking : Option Bool := do
  let card ← FabCards.throughEleDB.find? ⟨"ELE_209_R"⟩
  let block := attack "Test existing blocker" 1 1 0 false
  let (held, source) ← placeInHand (board [card, block]) payer card
  let (withFirst, first) ← placeInHand held opponent block
  let (withSecond, second) ← placeInHand withFirst opponent block
  let (ready, spare) ← placeInHand withSecond opponent block
  let defending ← begin ready (play source)
  let initial ← defending.combat.bind CombatChain.activeLink?
  let live ← initial.attack
  let guarded ← runActions defending [⟨.player opponent, .defendCard first⟩, ⟨.player opponent, .defendCard second⟩]
  let raised := applyChainLinkMod guarded payer live [] .self_ (.addPower (.const 2)) .thisChainLink
  let current ← raised.combat.bind CombatChain.activeLink?
  let dealt ← damage raised
  let done ← trigger dealt
  let another : Action := ⟨.player opponent, .defendCard spare⟩
  return (legalActions guarded).contains another && !(legalActions raised).contains another &&
    linkHasKeyword raised current .dominate && current.defendingFromHand.length == 2 &&
    linkTotalDefense raised current == 2 && done.lifeOf opponent == 24 && (done.locate spare).isNone

#guard thumpAfterBlocking == some true

end FabTest.EleClassGuardianAttackSimulations
