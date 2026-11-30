module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures
import Fab.Invariant.Info
meta import Fab.Invariant.Info

/-! # Monarch generic attack play and hit triggers -/

namespace FabTest.MonGenericTriggerSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (points : Nat := 1) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := points }

private def strike (name : String) (power : Int) (cost : Nat) (defense : Int := 2) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power,
               defense := some defense, cost := some { resources := cost, actionPoints := 1 } } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def defend (id : ObjId) : Action := ⟨.player opponent, .defendCard id⟩

private def damage (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- MON263–MON265 and MON278–MON280 evaluate life when paid, before the
-- triggered layer resolves. Subsequent life changes do not rewrite the check.
private def lifeScenario (power : Int) (dominate : Bool) (initialLife : Int) : Option Bool := do
  let base := strike "Test life comparison attack" power (if dominate then 3 else 2)
  let effect := if dominate then ContinuousMod.grantKeyword .dominate else .addPower (.const 3)
  let bounty := Effect.grant .self_ effect .thisChainLink
  let attack := { base with front := { base.front with abilities :=
    [.triggered .onPlay false none (some .lessLifeThanOpponent) { body := bounty }] } }
  let wall := strike "Test life-comparison defender" 1 0 1
  let (holding, id) ← placeInHand ((table [attack, wall]).setLife payer initialLife) payer attack
  let (withWall, first) ← placeInHand holding opponent wall
  let (ready, second) ← placeInHand withWall opponent wall
  let announced ← runActions ready [play id]
  let qualifies := initialLife < 30
  let changed := announced.setLife payer (if qualifies then 31 else 28)
  let triggered ← if qualifies then resolveTrigger changed else some changed
  let defending ← runActions triggered (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let blocked ← runActions defending [defend first]
  let hit ← damage blocked
  let bonus := if qualifies && !dominate then 3 else 0
  return announced.pendingTriggers.length == (if qualifies then 1 else 0) &&
    linkAttackPower defending link == (power + bonus).toNat &&
    linkHasKeyword defending link .dominate == (qualifies && dominate) &&
    (legalActions blocked).contains (defend second) == !(qualifies && dominate) &&
    hit.lifeOf opponent == 31 - power - bonus

#guard [4, 3, 2].all fun p => [29, 30, 31].all fun life => lifeScenario p false life == some true
#guard [6, 5, 4].all fun p => [29, 30, 31].all fun life => lifeScenario p true life == some true

-- MON275–MON277 have Dominate throughout defense but grant Go Again only
-- after a positive hit. The hit trigger can benefit even the one-power version.
private def overloadScenario (power : Int) (hit : Bool) : Option Bool := do
  let basic := strike "Test domineering hit attack" power 0
  let effect := Effect.grant .self_ (.grantKeyword .goAgain) .thisChainLink
  let attack := { basic with front := { basic.front with keywords := [.dominate], abilities :=
    [.triggered .onHit false none none { body := effect }] } }
  let wall := strike "Test full or zero defense" 1 0 (if hit then 0 else 3)
  let (holding, id) ← placeInHand (table [attack, wall]) payer attack
  let (withWall, first) ← placeInHand holding opponent wall
  let (ready, second) ← placeInHand withWall opponent wall
  let defending ← runActions ready (play id :: (passBoth ++ passBoth))
  let blocked ← runActions defending [defend first]
  let dealt ← damage blocked
  let rewarded ← if hit then resolveTrigger dealt else some dealt
  let resolved ← runActions rewarded passBoth
  let link ← resolved.combat.bind CombatChain.activeLink?
  return !(legalActions blocked).contains (defend second) &&
    linkHasKeyword resolved link .dominate && linkHasKeyword resolved link .goAgain == hit &&
    dealt.pendingTriggers.length == (if hit then 1 else 0) &&
    dealt.lifeOf opponent == (if hit then 30 - power else 30) &&
    (resolved.poolOf payer).actionPoints == (if hit then 1 else 0)

#guard [3, 2, 1].all fun p => [true, false].all fun hit => overloadScenario p hit == some true

-- MON272–MON274 grant an optional look only to the attacker. That private
-- result neither exposes the hand to other observers nor moves the cards.
private def scoutScenario (power : Int) (arsenal peek : Bool) : Option Bool := do
  let basic := strike "Test arsenal scout" power 0
  let card := { basic with front := { basic.front with abilities :=
    [.static_ (some .playedFromArsenal) .self_ (.grantKeyword .goAgain)] } }
  let candidate := strike "Test private hand card" 5 0
  let (holding, source) ← placeCard (table [card, candidate]) payer (if arsenal then .arsenal else .hand) card
  let (ready, rival) ← placeInHand holding opponent candidate
  let attacking ← runActions ready (play source :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let frame := Frame.run payer live false [] [.may .nop .nop]
  let (offered, _) ← (advance 64 { attacking with pending := frame :: attacking.pending } []).toOption
  let choice : Action := ⟨.player payer, .pickMay peek⟩
  let (chosen, publish) ← (step 64 offered choice).toOption
  let hand := Zone.player link.defender .hand
  let privateLook := if peek then some (viewZone link.defender chosen hand) else none
  let defending ← runActions chosen passBoth
  let hit ← damage defending
  let resolved ← runActions hit passBoth
  let sawCard := match privateLook with
    | some (.entries [some (.faceUp object)]) => object.kind.cardId? == some candidate.id
    | _ => false
  let hiddenPublic := match viewZone payer resolved hand, viewZone ⟨2⟩ resolved hand with
    | .countOnly 1, .countOnly 1 => true
    | _, _ => false
  return sawCard == peek && hiddenPublic && publish.isEmpty &&
    !(legalActions offered).contains ⟨.player opponent, .pickMay true⟩ &&
    (resolved.zone hand) == [rival] &&
    hit.lifeOf opponent == 30 - power &&
    (resolved.poolOf payer).actionPoints == (if arsenal then 1 else 0)

#guard [3, 2, 1].all fun p => [true, false].all fun arsenal => [true, false].all fun peek =>
  scoutScenario p arsenal peek == some true


-- MON266–MON268 use printed base power for the optional reveal and match
-- the searched card by name across different pitch printings.
private def belittleScenario (power : Int) (reveal take secondColor : Bool) : Option Bool := do
  let basic := strike "Test low-base reveal attack" power 1
  let name := "Test searched card name"
  let effect := Effect.prim (.searchDeck .controller { nameIn := [name] } (some 1) .hand true none)
  let optionalBranch : EffectDef := if reveal then
      { extraCosts := [{ cost := .revealHandCard { CardFilter.attackAction with maxPower := some 3 } }],
        body := effect } else {}
  let attack := { basic with front := { basic.front with keywords := [.goAgain], playEffect := some optionalBranch } }
  let candidate := strike "Test revealable three-base card" 3 0
  let tooLarge := strike "Test unrevealable four-base card" 4 0
  let sought : CardDef :=
    { id := ⟨"simulation-sought-red"⟩
      front := { name, types := [.action], pitch := some 1, color := some .red } }
  let blueFace := { sought.front with pitch := some 3, color := some .blue }
  let otherPrinting := { sought with id := ⟨"simulation-sought-blue"⟩, front := blueFace }
  let (holding, source) ← placeInHand (table [attack, candidate, tooLarge, sought, otherPrinting]) payer attack
  let (withPayment, choice) ← placeInHand holding payer candidate
  let (withLarge, large) ← placeInHand withPayment payer tooLarge
  let (withFirst, red) ← placeCard withLarge payer .deck sought
  let (withSecond, blue) ← placeCard withFirst payer .deck otherPrinting
  let (ready, decoy) ← placeCard withSecond payer .deck candidate
  let faceUpBonus : ContinuousEffect :=
    { id := ready.nextTimestamp, source := choice, controller := payer, target := .obj choice
      op := .addPower 2, timestamp := ⟨ready.nextTimestamp⟩ }
  let modified := { ready with activeEffects := [faceUpBonus] }
  let announcing ← runActions modified [play source]
  let pay (id : ObjId) : Action := ⟨.player payer, .pickHandCostCard id⟩
  let (paid, showed) ← if reveal then (step 64 announcing (pay choice)).toOption else some (announcing, [])
  let seeing ← runActions paid passBoth
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let requested := if secondColor then blue else red
  let searched ← if reveal then do
      let getting := if take then [pick (some requested)] else []
      let shuffling ← runActions seeing (getting ++ [pick none])
      runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone (.player payer .deck)).reverse⟩]
    else some seeing
  let defending ← runActions searched passBoth
  let hit ← damage defending
  let resolved ← runActions hit passBoth
  return objEffectivePower modified choice == some 5 &&
    (legalActions announcing).contains (pay choice) == reveal &&
    !(legalActions announcing).contains (pay large) &&
    showed.contains (.revealed payer choice candidate.id) == reveal &&
    paid.locate choice == some (.player payer .hand) &&
    (legalActions seeing).contains (pick (some red)) == reveal &&
    (legalActions seeing).contains (pick (some blue)) == reveal &&
    !(legalActions seeing).contains (pick (some decoy)) &&
    (searched.zone (.player payer .hand)).length == (if reveal && take then 3 else 2) &&
    (searched.zone (.player payer .deck)).length == (if reveal && take then 2 else 3) &&
    hit.lifeOf opponent == 30 - power && (resolved.poolOf payer).actionPoints == 1

#guard [3, 2, 1].all fun p => [true, false].all fun reveal => [true, false].all fun take =>
  [true, false].all fun blue => belittleScenario p reveal take blue == some true

-- MON269–MON271 grant one bonus to a subsequent weapon attack after a hit.
-- An intervening attack action does not consume it.
private def brandishScenario (power : Int) (hit : Bool) : Option Bool := do
  let reward := Effect.grant (.nextAttack .weaponAttack) (.addPower (.const 1)) .thisTurn
  let basic := strike "Test weapon follow-up attack" power 1
  let attack := { basic with front := { basic.front with keywords := [.goAgain], abilities :=
    [.triggered .onHit false none none { body := reward }] } }
  let plain := strike "Test intervening attack" 1 0
  let wall := strike "Test defender of first attack" 0 0 3
  let axe : CardDef :=
    { id := ⟨"simulation-weapon-follow-up-axe"⟩
      front := { name := "Test same-type weapon pair", types := [.weapon], subtypes := [.axe, .oneHanded],
                 power := some 2, abilities := [.activated .action true {} [] none false
                   { body := .prim .weaponAttack }] } }
  let (holding, source) ← placeInHand (table [attack, plain, wall, axe] 4) payer attack
  let (withPlain, middle) ← placeInHand holding payer plain
  let (withWall, blocker) ← placeInHand withPlain opponent wall
  let (equipped, one) ← placeCard withWall payer .weapon axe
  let (ready, two) ← placeCard equipped payer .weapon axe
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  let guarded ← if hit then some defending else runActions defending [defend blocker]
  let dealt ← damage guarded
  let awarded ← if hit then resolveTrigger dealt else some dealt
  let resolved ← runActions awarded passBoth
  let takeAttack (state : GameState) (announce : Action) : Option (GameState × Nat) := do
    let live ← runActions state (announce :: (passBoth ++ passBoth))
    let link ← live.combat.bind CombatChain.activeLink?
    let damaged ← damage live
    let finished ← runActions damaged passBoth
    return (finished, linkAttackPower live link)
  let (missed, ordinaryPower) ← takeAttack resolved (play middle)
  let (first, weaponPower) ← takeAttack missed ⟨.player payer, .attackWeapon one⟩
  let (done, finalPower) ← takeAttack first ⟨.player payer, .attackWeapon two⟩
  return dealt.pendingTriggers.length == (if hit then 1 else 0) &&
    (resolved.poolOf payer).actionPoints == 4 &&
    ordinaryPower == 1 && weaponPower == (if hit then 3 else 2) && finalPower == 2 &&
    done.lifeOf opponent == (if hit then 24 - power else 25)

#guard [3, 2, 1].all fun power => [true, false].all fun hit => brandishScenario power hit == some true

end FabTest.MonGenericTriggerSimulations
