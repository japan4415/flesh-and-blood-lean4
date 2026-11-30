module

import FabCards.ThroughDyn
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughDyn
meta import FabTest.CruSimulationFixtures

namespace FabTest.DynOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) (turnPlayer : PlayerId := payer) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some turnPlayer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority turnPlayer 0] }
  (initial.setLife payer 30).setLife opponent 30

private def weapon (name : String) (kind : Subtype) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.weapon], subtypes := [.oneHanded, kind], power := some 2,
               abilities := [.activated .action false { actionPoints := 1 } [] none false
                 { body := .prim .weaponAttack }] } }

-- DYN082–DYN084 skip the sword and apply their bonus to one axe attack.
private def felling (id : CardId) (bonus : Nat) : Option Bool := do
  let card ← FabCards.throughDynDB.find? id
  let axe := weapon "Test axe for next-attack grant" .axe
  let sword := weapon "Test sword excluded from axe grant" .sword
  let start := (board [card, axe, sword]).setPool payer { resources := 3, actionPoints := 3 }
  let (withAxe, axeId) ← placeCard start payer .weapon axe
  let (withSword, swordId) ← placeCard withAxe payer .weapon sword
  let (ready, played) ← placeInHand withSword payer card
  let armed ← runActions ready (⟨.player payer, .playCard played⟩ :: passBoth)
  let observe (state : GameState) (source : ObjId) : Option (GameState × Nat) := do
    let defended ← runActions state (⟨.player payer, .attackWeapon source⟩ :: (passBoth ++ passBoth))
    let link ← defended.combat.bind CombatChain.activeLink?
    let closed ← runActions defended (⟨.player opponent, .defendDone⟩ ::
      (passBoth ++ passBoth ++ passBoth ++ passBoth))
    return (closed, linkAttackPower defended link)
  let (skipped, otherPower) ← observe armed swordId
  let (boosted, firstPower) ← observe skipped axeId
  let (finished, lastPower) ← observe boosted axeId
  return (armed.poolOf payer).resources == 0 && (armed.poolOf payer).actionPoints == 3 &&
    skipped.activeEffects.length == 1 && boosted.activeEffects.isEmpty &&
    otherPower == 2 && firstPower == 2 + bonus && lastPower == 2 &&
    finished.lifeOf opponent == 24 - Int.ofNat bonus

#guard [(⟨"DYN_082_R"⟩, 6), (⟨"DYN_083_Y"⟩, 5), (⟨"DYN_084_B"⟩, 4)].all fun (id, power) =>
  felling id power == some true

-- DYN027 wears down on successive chains and is destroyed when its defense reaches zero.
private def buckler : Option Bool := do
  let shield ← FabCards.throughDynDB.find? ⟨"DYN_027"⟩
  let threat : CardDef :=
    { id := ⟨"test-attack-facing-temper"⟩
      front := { name := "Test attack facing a Temper shield", types := [.action], subtypes := [.attack],
                 power := some 3, cost := some { actionPoints := 1 } } }
  let state := (board [shield, threat] opponent).setPool opponent { actionPoints := 2 }
  let (equipped, source) ← placeCard state payer .weapon shield
  let (holding, first) ← placeInHand equipped opponent threat
  let (ready, second) ← placeInHand holding opponent threat
  let rival := passBoth.reverse
  let block (s : GameState) (id : ObjId) : Option (GameState × Nat) := do
    let incoming ← runActions s (⟨.player opponent, .playCard id⟩ :: (rival ++ rival))
    let defending ← runActions incoming [⟨.player payer, .defendCard source⟩]
    let link ← defending.combat.bind CombatChain.activeLink?
    let settled ← runActions defending (⟨.player payer, .defendDone⟩ :: (rival ++ rival ++ rival ++ rival))
    return (settled, linkTotalDefense defending link)
  let (worn, firstDefense) ← block ready first
  let (spent, secondDefense) ← block worn second
  return firstDefense == 2 && secondDefense == 1 && worn.locate source == some (.player payer .weapon) &&
    (worn.obj? source).any (fun o => o.minusDefenseCounters == 1) && (spent.locate source).isNone &&
    (spent.zone (.player payer .graveyard)).any (fun o => (spent.cardDefOf? o).any (·.id == shield.id)) &&
    spent.lifeOf payer == 27

#guard buckler == some true

-- DYN236 may be sacrificed against arcane damage. Physical damage leaves it equipped.
private def tiara (accept : Bool) : Option Bool := do
  let card ← FabCards.throughDynDB.find? ⟨"DYN_236"⟩
  let (ready, source) ← placeCard (board [card]) payer .head card
  let raw := (applyDamageWithPrevention ready payer .physical 1).1
  let body := Effect.prim (.dealDamage .arcane (.seated payer) (.const 2))
  let (offered, _) ← (advance 64 { ready with pending := [.run opponent ⟨0⟩ false [] [body]] } []).toOption
  let (.chooseReplacement target _ [choice] true :: _) ← some offered.pending | none
  let resolved ← runActions offered [⟨.player payer, .pickReplacement (if accept then some choice else none)⟩]
  return target == payer && raw.locate source == some (.player payer .head) && raw.lifeOf payer == 29 &&
    (resolved.locate source).isNone == accept && resolved.lifeOf payer == (if accept then 29 else 28)

#guard [true, false].all fun accept => tiara accept == some true

end FabTest.DynOpeningSimulations
