module

import FabCards.ThroughHnt
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughHnt
meta import FabTest.CruSimulationFixtures

namespace FabTest.HntOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughHntDB, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 5, actionPoints := 3 }

private def announce (initial : GameState) (id : CardId) : Option GameState := do
  let card ← initial.cards.find? id
  let (ready, attack) ← placeInHand initial payer card
  runActions ready (⟨.player payer, .playCard attack⟩ :: (passBoth ++ passBoth))

private def reachDamage (defending : GameState) : Option GameState :=
  runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveHit (damaged : GameState) : Option GameState := do
  let [trigger] ← some damaged.pendingTriggers | none
  runActions damaged
    ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- Mark the Prey applies a fresh mark, including after a hit removed the previous mark.
private def markOnHit (alreadyMarked : Bool) : Option Bool := do
  let initial := if alreadyMarked then markPlayer board opponent else board
  let defending ← announce initial ⟨"HNT_038_R"⟩
  let damaged ← reachDamage defending
  let marked ← resolveHit damaged
  return damaged.lifeOf opponent == 27 && !isPlayerMarked damaged opponent &&
    isPlayerMarked marked opponent && !isPlayerMarked marked payer

#guard [false, true].all fun marked => markOnHit marked == some true

-- Plunge's live power uses the mark; a hit clears it immediately, while a fully blocked hit does not.
private def plunge (marked blocked : Bool) : Option Bool := do
  let initial := if marked then markPlayer board opponent else board
  let block ← initial.cards.find? ⟨"WTR_203_R"⟩
  let (first, blocker) ← placeInHand initial opponent block
  let (stocked, other) ← placeInHand first opponent block
  let defending ← announce stocked ⟨"HNT_041_R"⟩
  let link ← defending.combat.bind CombatChain.activeLink?
  let defend := if blocked then [⟨.player opponent, .defendCard blocker⟩,
    ⟨.player opponent, .defendCard other⟩] else []
  let guarded ← runActions defending defend
  let damaged ← reachDamage guarded
  return linkAttackPower defending link == (if marked then 4 else 3) &&
    isPlayerMarked damaged opponent == (marked && blocked) &&
    damaged.lifeOf opponent == (if blocked then 30 else if marked then 26 else 27)

#guard [false, true].all fun marked => [false, true].all fun blocked => plunge marked blocked == some true

-- A single equipment activates Piercing and the successful weapon hit marks the defending hero.
private def piercing : Option Bool := do
  let weapon ← board.cards.find? ⟨"HNT_009"⟩
  let helm ← board.cards.find? ⟨"WTR_155"⟩
  let (armed, source) ← placeCard board payer .weapon weapon
  let (ready, armor) ← placeCard armed opponent .head helm
  let defending ← runActions ready (⟨.player payer, .attackWeapon source⟩ :: (passBoth ++ passBoth))
  let base ← defending.combat.bind CombatChain.activeLink?
  let guarded ← runActions defending [⟨.player opponent, .defendCard armor⟩]
  let equipped ← guarded.combat.bind CombatChain.activeLink?
  let damaged ← reachDamage guarded
  let marked ← resolveHit damaged
  return linkAttackPower defending base == 1 && linkAttackPower guarded equipped == 2 &&
    linkHasKeyword defending base .goAgain && marked.lifeOf opponent == 29 && isPlayerMarked marked opponent

#guard piercing == some true

-- An attack trigger can grant Go Again based on the defending hero's mark.
private def scuttle (marked : Bool) : Option Bool := do
  let initial := if marked then markPlayer board opponent else board
  let card ← initial.cards.find? ⟨"HNT_047_R"⟩
  let (ready, source) ← placeInHand initial payer card
  let attack ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let resolved ← if marked then resolveHit attack else some attack
  let link ← resolved.combat.bind CombatChain.activeLink?
  return linkHasKeyword resolved link .goAgain == marked

#guard [false, true].all fun marked => scuttle marked == some true

-- The optional Huntsman ability uses the hero it actually hit after the sacrifice.
private def huntsman (destroy : Bool) : Option Bool := do
  let card ← board.cards.find? ⟨"HNT_010"⟩
  let (armed, source) ← placeCard (markPlayer board opponent) payer .weapon card
  let (ready, idleWeapon) ← placeCard armed payer .weapon card
  let defending ← runActions ready (⟨.player payer, .attackWeapon source⟩ :: (passBoth ++ passBoth))
  let damaged ← reachDamage defending
  let optional ← resolveHit damaged
  let result ← runActions optional [⟨.player payer, .pickMay destroy⟩]
  return objEffectivePower defending idleWeapon == some 1 &&
    result.lifeOf opponent == 28 && isPlayerMarked result opponent == destroy &&
    (result.locate source == none) == destroy

#guard [false, true].all fun destroy => huntsman destroy == some true

end FabTest.HntOpeningSimulations
