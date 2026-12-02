module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.DefendingEquipmentSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.DYN FabCards.EVO

private def ordinary (assassin : Bool := false) : CardDef :=
  { id := ⟨"Defending equipment test attack"⟩
    front :=
      { name := "Defending equipment test attack", types := [.action], subtypes := [.attack]
        supertypes := if assassin then [.class_ .assassin] else [.generic]
        power := some 4, defense := some 4, cost := some { actionPoints := 1 } } }

private def equipment (slot : Subtype) : CardDef :=
  let name := if slot == .head then "Test Temper helmet" else "Test Temper chest"
  { id := ⟨name⟩
    front :=
      { name, types := [.equipment], subtypes := [slot], defense := some 2, keywords := [.temper] } }

private def dagger : CardDef :=
  { id := ⟨"Test Assassin dagger token"⟩
    front :=
      { name := "Test Assassin dagger token", types := [.token, .weapon], subtypes := [.dagger, .oneHanded]
        supertypes := [.class_ .assassin], power := some 2, abilities := [FabCards.WTR.weaponAttackAbility 0] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 8 }

private def openAttack (s : GameState) (action : ActionKind) : Option GameState :=
  runActions s (⟨.player payer, action⟩ :: passBoth ++ passBoth)

private def onChain (s : GameState) (card : CardDef) : Option ObjId :=
  (s.zone .combatChain).find? (fun id => (s.cardDefOf? id).any (·.id == card.id))

private def boostArmor (card : CardDef) (count : Nat) : Option Bool := do
  let attack := ordinary false
  let head := equipment .head
  let chest := equipment .chest
  let (s, id) ← placeInHand (board [card, attack, head, chest]) payer card
  let (s, basicBlock) ← placeInHand s opponent attack
  let (s, helmet) ← placeCard s opponent .head head
  let (s, vest) ← placeCard s opponent .chest chest
  let openChain ← openAttack s (.playCard id)
  let guarding ← runActions openChain ((basicBlock :: ([helmet, vest].take count)).map fun id =>
    ⟨.player opponent, .defendCard id⟩)
  let link ← guarding.combat.bind CombatChain.activeLink?
  let remaining := (onChain guarding head).map (fun armor => (destroyObject guarding armor).1) |>.getD guarding
  let printed := (card.front.power.getD 0).toNat
  return linkAttackPower guarding link == printed + count &&
    linkAttackPower remaining link == printed + (count - 1)

#guard [EVO_210_R, EVO_211_Y, EVO_212_B, EVO_213_R, EVO_214_Y, EVO_215_B].all fun card =>
  [0, 1, 2].all fun count => boostArmor card count == some true

private def scramble (pulse : CardDef) : Option Bool := do
  let attack := ordinary false
  let head := equipment .head
  let chest := equipment .chest
  let (s, first) ← placeInHand (board [pulse, attack, head, chest]) payer attack
  let (s, next) ← placeInHand s payer pulse
  let (s, helmet) ← placeCard s opponent .head head
  let (s, vest) ← placeCard s opponent .chest chest
  let earlier ← openAttack s (.playCard first)
  let guarded ← runActions earlier [⟨.player opponent, .defendCard helmet⟩]
  let headOnChain ← onChain guarded head
  let linkResolved ← runActions guarded (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)
  let second ← openAttack linkResolved (.playCard next)
  let blocking ← runActions second [⟨.player opponent, .defendCard vest⟩]
  let chestOnChain ← onChain blocking chest
  let attacker ← onChain blocking pulse
  let removed := (destroyObject blocking attacker).1
  let (closed, events) := closeCombatChainStep blocking
  return objEffectiveDefense guarded headOnChain == some 2 &&
    objEffectiveDefense blocking headOnChain == some 1 &&
    objEffectiveDefense blocking chestOnChain == some 1 &&
    objEffectiveDefense removed headOnChain == some 2 && objEffectiveDefense removed chestOnChain == some 2 &&
    events.contains (.destroyed headOnChain) && events.contains (.destroyed chestOnChain) &&
    (closed.zone (.player opponent .graveyard)).length == 2

#guard [DYN_095_R, DYN_096_Y, DYN_097_B].all fun card => scramble card == some true

private def shredScenario (card : CardDef) (amount : Int) (assassin : Bool) (tokenWeapon : Bool := false) :
    Option Bool := do
  let attack := ordinary assassin
  let head := equipment .head
  let (s, reagent) ← placeInHand (board [card, attack, head, dagger]) payer card
  let (s, guard) ← placeCard s opponent .head head
  let (s, attackId) ← if tokenWeapon then
    addObject s (.player payer .weapon)
      { kind := .token dagger.id
        owner := payer
        controller := payer
        timestamp := ⟨0⟩ } .top
    else placeInHand s payer attack
  let awaiting ← openAttack s (if tokenWeapon then .attackWeapon attackId else .playCard attackId)
  let blocked ← runActions awaiting (⟨.player opponent, .defendCard guard⟩ ::
    (⟨.player opponent, .defendDone⟩ :: passBoth))
  let actual ← onChain blocked head
  let play : Action := ⟨.player payer, .playCard reagent⟩
  let legal := (legalActions blocked).contains play
  if !assassin && !tokenWeapon then return !legal
  let resolved ← runActions blocked (play :: ⟨.player payer, .pickObjectTarget actual⟩ :: passBoth)
  let link ← resolved.combat.bind CombatChain.activeLink?
  let (closed, _) := closeCombatChainStep resolved
  return legal && objEffectiveDefense blocked actual == some 2 &&
    objEffectiveDefense resolved actual == some (2 - amount) && linkTotalDefense resolved link == 0 &&
    closed.activeEffects.all (·.duration != .thisCombatChain)

#guard [(DYN_130_R, 4), (DYN_131_Y, 3), (DYN_132_B, 2)].all fun (card, amount) =>
  [false, true].all fun assassin => shredScenario card amount assassin == some true
#guard shredScenario DYN_130_R 4 true true == some true

end FabTest.DefendingEquipmentSimulations
