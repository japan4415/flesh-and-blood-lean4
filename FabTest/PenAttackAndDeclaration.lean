module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenAttackAndDeclaration

open Fab FabCards FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 3
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (((s.setLife payer 30).setLife opponent 30).setPool payer (AssetPool.empty.addActionPoints 1))

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def token (s : GameState) (owner : PlayerId) (card : CardDef) (tapped : Bool := false) :
    Option (GameState × ObjId) :=
  addObject s (.player owner .permanent) {
    kind := .token card.id, owner, controller := owner, timestamp := ⟨0⟩, tapped }

private def attack (s : GameState) (card : CardDef) (bonus : Int := 0)
    (zone : Zone := .combatChain) : Option (GameState × ChainLink) := do
  let (s, id) ← addObject s zone {
    kind := .card ⟨s.nextId⟩ card.id, owner := payer, controller := payer, timestamp := ⟨s.nextId⟩ }
  return (s, {
    linkId := ⟨s.nextId⟩, attacker := payer, defender := opponent, attack := some id
    attackLki := captureLki s id payer, powerBonus := bonus, powerGains := bonus.toNat })

private def fixtureAttack : CardDef :=
  { id := ⟨"PEN attack fixture"⟩
    front := {
      name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 4
      keywords := [.dominate, .goAgain], abilities := [.static_ none .self_ (.nonBlockDefenseLimit 1)] } }

private def gentleBreeze : Option Bool := do
  let card := PEN.PEN_034_R
  let (s, old) ← attack (board [card, fixtureAttack]) fixtureAttack 3
  let (s, breeze) ← attack s card
  let (s, pending) ← attack s fixtureAttack 2 .stack
  let pendingId ← pending.attack
  let breezeId ← breeze.attack
  let linked := { s with combat := some { step := .reaction, links := [breeze, old] } }
  let unlinked := { s with combat := some { step := .reaction, links := [old] } }
  let suppressed := { linked with activeEffects := [{
    id := 0, source := breezeId, controller := opponent, target := .obj breezeId
    op := .loseAllAbilities, duration := .thisCombatChain, timestamp := ⟨100⟩ }] }
  return card.wfBool && linkBasePower linked old == 1 && linkAttackPower linked old == 4 &&
    linkBasePower linked breeze == card.front.power.getD 0 &&
    (linked.characteristics pendingId).any (·.basePower == some 1) &&
    linkBasePower unlinked old == 4 && linkBasePower suppressed old == 4

private def proxyBreezeAndTiger : Option Bool := do
  let breeze := PEN.PEN_034_R
  let weapon : CardDef := {
    id := ⟨"PEN fixture sword"⟩
    front := { name := "Fixture Sword", types := [.weapon], subtypes := [.sword], power := some 3 } }
  let (s, source) ← addObject (board [breeze, weapon]) .combatChain {
    kind := .card ⟨100⟩ weapon.id, owner := payer, controller := payer
    timestamp := ⟨0⟩, plusPowerCounters := 1 }
  let lki := captureLki s source payer
  let (s, proxy) ← addObject s .combatChain {
    kind := .attackProxy source (some lki), owner := payer, controller := payer, timestamp := ⟨2⟩ }
  let weaponLink : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent
    attack := some proxy, attackSource := some source, attackLki := lki, powerBonus := 2, powerGains := 2 }
  let (s, next) ← attack s breeze
  let linked := { s with combat := some { step := .defend, links := [next, weaponLink] } }
  let limited := applyChainLinkMod linked opponent source [] (.player (.seated payer)) .cantGainPower .thisTurn
  return linkBasePower linked weaponLink == 1 && linkAttackPower linked weaponLink == 4 &&
    linkAttackPower limited weaponLink == 1 && (limited.characteristics source).any (·.power == some 4)

private def tigerTrap : Option Bool := do
  let card := PEN.PEN_083_R
  let (s, first) ← attack (board [card, fixtureAttack]) fixtureAttack 1
  let (s, second) ← attack s fixtureAttack 2
  let (s, third) ← attack s fixtureAttack 3
  let (s, trap) ← placeCard s opponent .hand card
  let linked := { s with
    combat := some { step := .reaction, links := [third, second, first] }
    pending := [.priority opponent 0] }
  let tooFew := { linked with combat := some { step := .reaction, links := [third, second] } }
  let reactions : List Action := ⟨.player opponent, .playCard trap⟩ :: passBoth.reverse
  let silent ← runActions tooFew reactions
  let triggered ← runActions linked reactions
  let resolved ← resolveSingleTrigger triggered
  let (later, fourth) ← attack resolved fixtureAttack 5 .stack
  let id ← fourth.attack
  return card.wfBool && silent.pendingTriggers.isEmpty &&
    linkAttackPower resolved first == 4 && linkAttackPower resolved third == 4 &&
    cardPowerGainForbidden later id

private def rainbowTrap : Option Bool := do
  let card := PEN.PEN_085_R
  let (s, previous) ← attack (board [card, fixtureAttack]) fixtureAttack 1
  let (s, current) ← attack s fixtureAttack 3
  let (s, trap) ← placeCard s opponent .hand card
  let linked := { s with
    combat := some { step := .reaction, links := [current, previous] }
    pending := [.priority opponent 0] }
  let unboosted := { linked with combat := linked.combat.map fun chain =>
    { chain with links := [{ current with powerBonus := 0, powerGains := 0 }, previous] } }
  let reactions : List Action := ⟨.player opponent, .playCard trap⟩ :: passBoth.reverse
  let silent ← runActions unboosted reactions
  let triggered ← runActions linked reactions
  let resolved ← resolveSingleTrigger triggered
  let id ← current.attack
  let renewed := applyChainLinkMod resolved payer id [] (.paidAttack id) (.grantKeyword .goAgain) .thisChainLink
  let live ← renewed.combat.bind CombatChain.activeLink?
  return card.wfBool && silent.pendingTriggers.isEmpty &&
    linkAttackPower renewed live == 5 && !linkHasKeyword renewed live .goAgain &&
    !linkHasKeyword renewed live .dominate && linkHasKeyword renewed previous .dominate &&
    (renewed.characteristics id).any (·.abilitiesLost)

private def cup (card : CardDef) (mode : Nat) (added : ColorStrip) (blanched : Bool) : Option Bool := do
  let (s, held) ← placeInHand (board [card]) payer card
  let hidden := if blanched then { s with activeEffects := [{
    id := 0, source := held, controller := opponent, target := .player payer
    op := .loseOwnedBaseProperty .color, timestamp := ⟨0⟩ }] } else s
  let choosing ← runActions hidden [act (.playCard held)]
  let paid ← runActions choosing [act (.pickMode mode)]
  let stack ← (paid.zone .stack).head?
  let linked ← runActions paid passBoth
  let attack ← (linked.combat.bind CombatChain.activeLink?).bind (·.attack)
  let colorSet := fun (current : GameState) (id : ObjId) =>
    ((current.objectFace? id).map (·.colors)).getD []
  let colors := ((if blanched then [] else card.front.color.toList) ++ [added]).eraseDups
  return card.wfBool && colorSet choosing stack == (if blanched then [] else card.front.color.toList) &&
    colorSet paid stack == colors && colorSet linked attack == colors &&
    colors.all (fun color => paid.cardColorsPlayedThisTurn.contains (payer, color, stack)) &&
    (linked.objectFace? attack).any (fun face => colors.all fun color =>
      cardFaceMatches { color := some color } face)

private def prohibitedCupChoice : Option Bool := do
  let card := PEN.PEN_040_R
  let (s, held) ← placeInHand (board [card]) payer card
  let restricted := { s with activeEffects := [{
    id := 0, source := held, controller := opponent, target := .player payer
    op := .cantPlayColor .blue, timestamp := ⟨0⟩ }] }
  let choosing ← runActions restricted [act (.playCard held)]
  return (legalActions choosing).contains (act (.pickMode 0)) &&
    !(legalActions choosing).contains (act (.pickMode 2))

private def seismic (zero removeTarget : Bool) : Option Bool := do
  let card := PEN.PEN_020_R
  let surge := WTR.WTR_075
  let rivalAura := OUT.OUT_234
  let (s, held) ← placeInHand (board [card, surge, rivalAura]) payer card
  let (s, own) ← token s payer surge
  let (s, alreadyTapped) ← token s payer surge true
  let (s, their) ← token s opponent rivalAura
  let choosing ← runActions s [act (.playCard held)]
  let declared ← runActions choosing [act (.pickVariableResources (some (if zero then 0 else 1)))]
  let paid ← if zero then some declared else
    runActions declared [act (.pickShuffleCard (some their)), act (.pickShuffleCard none),
      act (.pickObjectTarget own)]
  let (ready, _) ← if removeTarget then some (destroyManyObjs paid [their]) else some (paid, [])
  let resolved ← runActions ready passBoth
  return card.wfBool && !(legalActions choosing).contains (act (.pickVariableResources (some 2))) &&
    (paid.obj? own).any (·.tapped == !zero) && (paid.obj? alreadyTapped).any (·.tapped) &&
    (resolved.obj? their).isSome == zero && (resolved.obj? own).isSome &&
    (resolved.poolOf payer).actionPoints == 1

private def seismicSameToken : Option Bool := do
  let card := PEN.PEN_020_R
  let surge := WTR.WTR_075
  let (s, held) ← placeInHand (board [card, surge]) payer card
  let (s, own) ← token s payer surge
  let paid ← runActions s [
    act (.playCard held), act (.pickVariableResources (some 1)),
    act (.pickShuffleCard (some own)), act (.pickShuffleCard none), act (.pickObjectTarget own) ]
  let resolved ← runActions paid passBoth
  return (paid.obj? own).any (·.tapped) && (resolved.obj? own).isNone

#guard [PEN.PEN_020_R, PEN.PEN_034_R, PEN.PEN_040_R, PEN.PEN_041_Y, PEN.PEN_042_B,
    PEN.PEN_083_R, PEN.PEN_085_R].all (fun card =>
  (PEN.penCards.find? (·.id == card.id)).any (·.status == .full))

#guard gentleBreeze == some true
#guard proxyBreezeAndTiger == some true
#guard tigerTrap == some true
#guard rainbowTrap == some true
#guard cup PEN.PEN_040_R 2 .blue false == some true
#guard cup PEN.PEN_041_Y 0 .red false == some true
#guard cup PEN.PEN_042_B 2 .blue false == some true
#guard cup PEN.PEN_040_R 1 .yellow true == some true
#guard prohibitedCupChoice == some true
#guard seismic false false == some true
#guard seismic false true == some true
#guard seismic true false == some true
#guard seismicSameToken == some true

end FabTest.PenAttackAndDeclaration
