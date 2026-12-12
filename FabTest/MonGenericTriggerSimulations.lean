module

import FabCards.MON
meta import FabCards.MON

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures
import Fab.Invariant.Info
meta import Fab.Invariant.Info
import FabDriver.BrowserDuel
meta import FabDriver.BrowserDuel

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
private def lifeScenario (attack : CardDef) (dominate : Bool) (initialLife : Int) : Option Bool := do
  let power := attack.front.power.getD 0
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

#guard [FabCards.MON.MON_263_R, FabCards.MON.MON_264_Y, FabCards.MON.MON_265_B].all fun card =>
  [29, 30, 31].all fun life => lifeScenario card false life == some true
#guard [FabCards.MON.MON_278_R, FabCards.MON.MON_279_Y, FabCards.MON.MON_280_B].all fun card =>
  [29, 30, 31].all fun life => lifeScenario card true life == some true

-- MON275–MON277 have Dominate throughout defense but grant Go Again only
-- after a positive hit. The hit trigger can benefit even the one-power version.
private def overloadScenario (attack : CardDef) (hit : Bool) : Option Bool := do
  let power := attack.front.power.getD 0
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

#guard [FabCards.MON.MON_275_R, FabCards.MON.MON_276_Y, FabCards.MON.MON_277_B].all fun card =>
  [true, false].all fun hit => overloadScenario card hit == some true

-- MON272–MON274 grant an optional look only to the attacker. That private
-- result neither exposes the hand to other observers nor moves the cards.
private def scoutScenario (card : CardDef) (arsenal peek : Bool) : Option Bool := do
  let power ← card.front.power
  let candidate := strike "Test private hand card" 5 0
  let (holding, source) ← placeCard (table [card, candidate]) payer (if arsenal then .arsenal else .hand) card
  let (ready, rival) ← placeInHand holding opponent candidate
  let attacking ← runActions ready (play source :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let offered ← resolveTrigger attacking
  let choice : Action := ⟨.player payer, .pickMay peek⟩
  let (chosen, publish) ← (step 64 offered choice).toOption
  let hand := Zone.player link.defender .hand
  let resumed ← if peek then runActions chosen [⟨.player payer, .pickShuffleCard none⟩] else some chosen
  let defending ← runActions resumed passBoth
  let hit ← damage defending
  let resolved ← runActions hit passBoth
  let looked := (view payer chosen).selectionChoices
  let others := (view opponent chosen).selectionChoices ++ (view ⟨2⟩ chosen).selectionChoices
  let inspection (state : GameState) (seat : UInt32) :=
    ((FabDriver.browserDuelView ⟨state, ⟨0⟩, {}⟩ seat).splitOn "\n").find? (·.startsWith "z\tinspection\t")
  let expected := s!"z\tinspection\t1\t{rival.n}:{candidate.id.val}"
  return looked == (if peek then [(rival, candidate.id)] else []) && others.isEmpty &&
    (view payer resumed).selectionChoices.isEmpty && publish.isEmpty &&
    inspection chosen 0 == (if peek then some expected else none) &&
    (inspection chosen 1).isNone && (inspection resumed 0).isNone &&
    !(legalActions offered).contains ⟨.player opponent, .pickMay true⟩ &&
    (resolved.zone hand) == [rival] &&
    hit.lifeOf opponent == 30 - power &&
    (resolved.poolOf payer).actionPoints == (if arsenal then 1 else 0)

#guard [FabCards.MON.MON_272_R, FabCards.MON.MON_273_Y, FabCards.MON.MON_274_B].all fun card =>
  [true, false].all fun arsenal => [true, false].all fun peek => scoutScenario card arsenal peek == some true


-- MON266–MON268 use printed base power for the optional reveal and match
-- the searched card by name across different pitch printings.
private def belittleScenario (attack : CardDef) (reveal take secondColor : Bool) : Option Bool := do
  let power ← attack.front.power
  let candidate := strike "Test revealable three-base card" 3 0
  let tooLarge := strike "Test unrevealable four-base card" 4 0
  let sought := FabCards.MON.MON_296_R
  let otherPrinting := FabCards.MON.MON_298_B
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
  let offered ← runActions modified [play source]
  let announcing ← runActions offered [⟨.player payer, .pickMay reveal⟩]
  let pay (id : ObjId) : Action := ⟨.player payer, .pickHandCostCard id⟩
  let (paid, showed) ← if reveal then (step 64 announcing (pay choice)).toOption else some (announcing, [])
  let seeing ← if reveal then resolveTrigger paid else runActions paid passBoth
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let requested := if secondColor then blue else red
  let searched ← if reveal then do
      let getting := if take then [pick (some requested)] else []
      let shuffling ← runActions seeing (getting ++ [pick none])
      runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone (.player payer .deck)).reverse⟩]
    else some seeing
  let attacking ← if reveal then runActions searched passBoth else some searched
  let defending ← runActions attacking passBoth
  let hit ← damage defending
  let resolved ← runActions hit passBoth
  return objEffectivePower modified choice == some 5 &&
    (legalActions announcing).contains (pay choice) == reveal &&
    !(legalActions announcing).contains (pay large) &&
    paid.pendingTriggers.length == (if reveal then 1 else 0) &&
    showed.contains (.revealed payer choice candidate.id) == reveal &&
    paid.locate choice == some (.player payer .hand) &&
    (legalActions seeing).contains (pick (some red)) == reveal &&
    (legalActions seeing).contains (pick (some blue)) == reveal &&
    !(legalActions seeing).contains (pick (some decoy)) &&
    (searched.zone (.player payer .hand)).length == (if reveal && take then 3 else 2) &&
    (searched.zone (.player payer .deck)).length == (if reveal && take then 2 else 3) &&
    hit.lifeOf opponent == 30 - power && (resolved.poolOf payer).actionPoints == 1

#guard [FabCards.MON.MON_266_R, FabCards.MON.MON_267_Y, FabCards.MON.MON_268_B].all fun card =>
  [true, false].all fun reveal => [true, false].all fun take => [true, false].all fun blue =>
    belittleScenario card reveal take blue == some true

-- MON269–MON271 grant one bonus to a subsequent weapon attack after a hit.
-- An intervening attack action does not consume it.
private def brandishScenario (attack : CardDef) (hit : Bool) : Option Bool := do
  let power := attack.front.power.getD 0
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

#guard [FabCards.MON.MON_269_R, FabCards.MON.MON_270_Y, FabCards.MON.MON_271_B].all fun card =>
  [true, false].all fun hit => brandishScenario card hit == some true

end FabTest.MonGenericTriggerSimulations
