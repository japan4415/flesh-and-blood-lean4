module

import FabCards.EVR
import FabCards.MON
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.MON
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvrReactionEquipmentSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVR

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }
  funded.setPool opponent { resources := 8, actionPoints := 4 }

private def action (overpower : Bool := false) : CardDef :=
  { id := ⟨"Test attacking action for Havencall"⟩
    front := { name := "Test attacking action for Havencall", types := [.action],
               subtypes := [.attack], keywords := if overpower then [.overpower] else [],
               power := some 5, defense := some 2, cost := some { actionPoints := 1 } } }

private def instant (name : String) (wizard : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.instant], supertypes := if wizard then [.class_ .wizard] else [.generic] } }

private def sword : CardDef :=
  { id := ⟨"Test weapon for Helm"⟩
    front := { name := "Test weapon for Helm", types := [.weapon], subtypes := [.sword], power := some 2,
               abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def enterAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def reactions (s : GameState) (blocks : List Action := []) : Option GameState :=
  runActions s (blocks ++ (⟨.player opponent, .defendDone⟩ :: passBoth))

private def helm (bonus : Int) : Option Bool := do
  let top := instant "Test instant banished by Helm" false
  let (armed, blade) ← placeCard (board [EVR_053, sword, top]) payer .weapon sword
  let (equipped, gear) ← placeCard armed payer .head EVR_053
  let (ready, _) ← placeCard equipped payer .deck top
  let guarding ← runActions ready (⟨.player payer, .attackWeapon blade⟩ :: (passBoth ++ passBoth))
  let working ← reactions guarding
  let combat := working.combat.map fun chain =>
    chain.updateActiveLink fun link => { link with powerBonus := bonus }
  let changed := { working with combat }
  let use : Action := ⟨.player payer, .activateAbility gear 0⟩
  let permissible := (legalActions changed).contains use
  if bonus ≤ 2 then return !permissible
  let used ← runActions changed (use :: passBoth)
  let card ← (used.zone (.player payer .banished)).head?
  let closed := (closeCombatChainStep used).1
  return permissible && used.locate gear == none &&
    (used.cardDefOf? card).any (·.id == top.id) &&
    hasBanishedPlayPermission used payer card && !hasBanishedPlayPermission closed payer card

#guard [0, 2, 3].all fun boost => helm boost == some true

private def havencall (overpower block take keepHand : Bool) : Option Bool := do
  let attack := action overpower
  let rally := FabCards.MON.MON_281_R
  let other := instant "Test wrong Havencall deck name" false
  let (armed, amulet) ← placeCard (board [EVR_178_B, rally, attack, other]) opponent .permanent EVR_178_B
  let (stock, rallyId) ← placeCard armed opponent .deck rally
  let (stock, otherId) ← placeCard stock opponent .deck other
  let (stock, blockId) ← if block then placeInHand stock opponent attack else some (stock, ⟨0⟩)
  let stock ← if keepHand then (placeInHand stock opponent other).map Prod.fst else some stock
  let (ready, source) ← placeInHand stock payer attack
  let declaring ← enterAttack ready source
  let reacting ← reactions declaring (if block then [⟨.player opponent, .defendCard blockId⟩] else [])
  let priority ← runActions reacting [⟨.player payer, .pass⟩]
  let use : Action := ⟨.player opponent, .activateAbility amulet 0⟩
  if keepHand then return !(legalActions priority).contains use
  let searching ← runActions priority (use :: passBoth.reverse)
  let pick (id : Option ObjId) : Action := ⟨.player opponent, .pickShuffleCard id⟩
  let selected ← if take then runActions searching [pick (some rallyId)] else some searching
  let shuffling ← runActions selected [pick none]
  let deck := shuffling.zone (.player opponent .deck)
  let shuffled ← runActions shuffling [⟨.chance, .shuffleOrder deck.reverse⟩]
  let joined ← shuffled.combat.bind CombatChain.activeLink?
  let hasRally := joined.defending.any fun id => (shuffled.cardDefOf? id).any (·.id == rally.id)
  let wouldJoin := take && !(overpower && block)
  return !(legalActions searching).contains (pick (some otherId)) &&
    hasRally == wouldJoin && deck.contains rallyId == !wouldJoin &&
    shuffled.attackCardDefendersThisTurn.contains opponent == (block || wouldJoin) &&
    joined.defendedActionCount == (if block then 1 else 0) + (if wouldJoin then 1 else 0) &&
    shuffled.locate amulet == none

#guard [true, false].all fun overpower => [true, false].all fun block => [true, false].all fun take =>
  [true, false].all fun keepHand => havencall overpower block take keepHand == some true

private def sigil : Option Bool := do
  let attack := action false
  let wizard := instant "Test Wizard instant for Sigil" true
  let other := instant "Test generic instant for Sigil" false
  let (held, sigil) ← placeInHand (board [EVR_122_B, attack, wizard, other]) opponent EVR_122_B
  let (held, first) ← placeInHand held opponent wizard
  let (held, second) ← placeInHand held opponent wizard
  let (held, foe) ← placeInHand held payer wizard
  let (held, generic) ← placeInHand held opponent other
  let (ready, card) ← placeInHand held payer attack
  let defending ← enterAttack ready card
  let reacting ← reactions defending
  let played ← runActions reacting (⟨.player payer, .pass⟩ :: ⟨.player opponent, .playCard sigil⟩ :: passBoth.reverse)
  let playOpponent (s : GameState) (id : ObjId) : Option GameState :=
    runActions s [⟨.player payer, .pass⟩, ⟨.player opponent, .playCard id⟩]
  let resolveDefender (state : GameState) : Option GameState := do
    let [trigger] := state.pendingTriggers | none
    runActions state ([⟨.player payer, .pickTriggerStart opponent⟩,
      ⟨.player opponent, .pickTrigger trigger.id⟩] ++ passBoth.reverse)
  let firstLayer ← playOpponent played first
  let stronger ← resolveDefender firstLayer
  let next ← runActions stronger passBoth
  let foePlayed ← runActions next (⟨.player payer, .playCard foe⟩ :: passBoth)
  let genericPlayed ← playOpponent foePlayed generic
  let settled ← runActions genericPlayed passBoth.reverse
  let secondLayer ← playOpponent settled second
  let strongest ← resolveDefender secondLayer
  let link ← strongest.combat.bind CombatChain.activeLink?
  let [defense] ← some link.defending | none
  return firstLayer.pendingTriggers.length == 1 && genericPlayed.pendingTriggers.isEmpty &&
    foePlayed.pendingTriggers.isEmpty && secondLayer.pendingTriggers.length == 1 &&
    cardDefenseOnLink strongest link defense == 6

#guard sigil == some true

private def reactionPhantasm (reducePower : Bool) : Option Bool := do
  let base := action false
  let attack := { base with front := { base.front with keywords := [.phantasm] } }
  let rally := FabCards.MON.MON_281_R
  let (armed, amulet) ← placeCard (board [EVR_178_B, rally, attack]) opponent .permanent EVR_178_B
  let (stock, rallyId) ← placeCard armed opponent .deck rally
  let (ready, source) ← placeInHand stock payer attack
  let guarding ← enterAttack ready source
  let reacting ← reactions guarding
  let priority ← runActions reacting [⟨.player payer, .pass⟩]
  let active ← runActions priority (⟨.player opponent, .activateAbility amulet 0⟩ :: passBoth.reverse)
  let pick (id : Option ObjId) : Action := ⟨.player opponent, .pickShuffleCard id⟩
  let shuffled ← runActions active [pick (some rallyId), pick none, ⟨.chance, .shuffleOrder []⟩]
  let [layer] := shuffled.pendingTriggers | none
  let link ← shuffled.combat.bind CombatChain.activeLink?
  let [defender] := link.defending | none
  let stacked ← runActions shuffled [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger layer.id⟩]
  let changed := if reducePower then applyChainLinkMod stacked payer layer.source []
    (.obj (.declared defender)) (.addPower (.const (-1))) .thisTurn
    else stacked
  let settled ← runActions changed passBoth
  return settled.combat.isSome == reducePower &&
    (settled.zone .combatChain).contains defender == reducePower &&
    (settled.zone .stack).isEmpty && settled.lifeOf opponent == 40

#guard [false, true].all fun reducePower => reactionPhantasm reducePower == some true

end FabTest.EvrReactionEquipmentSimulations
