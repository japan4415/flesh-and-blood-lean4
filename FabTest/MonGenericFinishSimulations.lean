module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Monarch generic follow-up actions, item, and graveyard targets -/

namespace FabTest.MonGenericFinishSimulations

open Fab FabTest.CruSimulationFixtures

private def table (cards : List CardDef) (points : Nat := 3) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 5, actionPoints := points }

private def attack (name : String) (power : Int) (cost : Nat) (defense : Int := 2) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense
               cost := some { actionPoints := 1, resources := cost } } }

private def action (name : String) (cost : Nat) (body : Effect) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], defense := some 2, keywords := [.goAgain],
               cost := some { actionPoints := 1, resources := cost }, playEffect := some { body } } }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def damage (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

-- MON296–MON298 retain the bonus through an above-threshold play and consume
-- it just once when the next attack's printed power qualifies.
private def minnowScenario (bonus : Int) : Option Bool := do
  let qualifier := { CardFilter.attackAction with maxPower := some 3 }
  let spell := action "Test low-base follow-up" 0 (.grant (.nextCardPlayed qualifier) (.addPower (.const bonus)) .thisTurn)
  let large := attack "Test unqualified four-power attack" 4 0
  let small := attack "Test qualified three-power attack" 3 0
  let (holding, setup) ← placeInHand (table [spell, large, small]) payer spell
  let (withLarge, more) ← placeInHand holding payer large
  let (withSmall, first) ← placeInHand withLarge payer small
  let (ready, second) ← placeInHand withSmall payer small
  let prepared ← runActions ready (play setup :: passBoth)
  let swing (s : GameState) (id : ObjId) : Option (GameState × Nat) := do
    let defending ← runActions s (play id :: (passBoth ++ passBoth))
    let link ← defending.combat.bind CombatChain.activeLink?
    let hit ← damage defending
    let resolved ← runActions hit passBoth
    return (resolved, linkAttackPower defending link)
  let (skipped, skippedPower) ← swing prepared more
  let (boosted, boostedPower) ← swing skipped first
  let (final, laterPower) ← swing boosted second
  return prepared.activeEffects.length == 1 && skipped.activeEffects.length == 1 &&
    boosted.activeEffects.isEmpty && (prepared.poolOf payer).actionPoints == 3 &&
    [skippedPower, boostedPower, laterPower] == [4, (3 + bonus).toNat, 3] &&
    final.lifeOf opponent == 20 - bonus

#guard [3, 2, 1].all fun bonus => minnowScenario bonus == some true

-- MON299–MON301 give both the power and the hit instruction to one attack.
-- A blocked attack goes to the graveyard on close and leaves the deck alone.
private def recitalScenario (bonus : Int) (hit : Bool) : Option Bool := do
  let effect := Effect.seqL
    [.grant (.nextCardPlayed .attackAction) (.addPower (.const bonus)) .thisTurn,
     .grant (.nextAttack .attackAction)
      (.grantTrigger .onHit none (.prim (.moveCard .self_ .deck .bottom true))) .thisTurn]
  let prelude := action "Test return-on-hit setup" 1 effect
  let first := attack "Test recited attack" 3 0
  let second := attack "Test next unmodified attack" 2 0
  let cover := attack "Test complete block" 0 0 6
  let (holding, spell) ← placeInHand (table [prelude, first, second, cover]) payer prelude
  let (withFirst, source) ← placeInHand holding payer first
  let (withSecond, later) ← placeInHand withFirst payer second
  let (withTop, top) ← placeCard withSecond payer .deck cover
  let (ready, blocker) ← placeInHand withTop opponent cover
  let prepared ← runActions ready (play spell :: passBoth)
  let defending ← runActions prepared (play source :: (passBoth ++ passBoth))
  let link ← defending.combat.bind CombatChain.activeLink?
  let guarded ← if hit then some defending else runActions defending [⟨.player opponent, .defendCard blocker⟩]
  let dealt ← damage guarded
  let afterTrigger ← if hit then do
      let [queued] ← some dealt.pendingTriggers | none
      runActions dealt ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger queued.id⟩] ++ passBoth)
    else some dealt
  let closed ← runActions afterTrigger (passBoth ++ passBoth)
  let next ← runActions closed (play later :: (passBoth ++ passBoth))
  let nextLink ← next.combat.bind CombatChain.activeLink?
  let deck := closed.zone (.player payer .deck)
  return linkAttackPower defending link == (3 + bonus).toNat &&
    (prepared.poolOf payer).resources == 4 && (prepared.poolOf payer).actionPoints == 3 &&
    dealt.pendingTriggers.length == (if hit then 1 else 0) && deck.head? == some top &&
    deck.length == (if hit then 2 else 1) &&
    (!hit || (deck.getLast?.bind closed.cardDefOf?).any (·.id == first.id)) &&
    ((closed.zone (.player payer .graveyard)).any (fun id => (closed.cardDefOf? id).any (·.id == first.id))) == !hit &&
    linkAttackPower next nextLink == 2 && nextLink.grantedAbilities.isEmpty

#guard [3, 2, 1].all fun bonus => [true, false].all fun hit => recitalScenario bonus hit == some true

-- MON302 remains in the arena after resolution. Spellvoid can destroy it
-- to prevent one point of arcane damage, and leaves other damage alone.
private def talismanScenario (arcane accept : Bool) : Option Bool := do
  let base := action "Test protective arena item" 0 .nop
  let item := { base with front := { base.front with subtypes := [.item], keywords := [.goAgain, .spellvoid 1] } }
  let (ready, source) ← placeInHand (table [item]) payer item
  let paid ← runActions ready [play source]
  let installed ← runActions paid passBoth
  let [permanent] ← some (installed.zone (.player payer .permanent)) | none
  let kind := if arcane then DamageKind.arcane else .physical
  let replacement : ReplacementEffect :=
    { id := 1, source := permanent, controller := payer, stage := .prevention,
      action := .spellvoidPrevent 1, optional := true }
  let proposed : ReplacementState := { event := .damage payer kind 2 }
  let accepted := applyReplacementPipeline (if accept then [1] else []) [replacement] proposed
  let (damaged, _) := settleDamage installed payer kind accepted
  let used := arcane && accept
  return (paid.zone (.player payer .permanent)).isEmpty &&
    (installed.characteristics permanent).any (fun c => c.subtypes.contains .item && c.keywords.contains (.spellvoid 1)) &&
    (installed.poolOf payer).actionPoints == 3 && (installed.poolOf payer).resources == 5 &&
    damaged.lifeOf payer == (if used then 29 else 28) &&
    (damaged.zone (.player payer .permanent)).isEmpty == used &&
    (damaged.zone (.player payer .graveyard)).length == (if used then 1 else 0)

#guard [true, false].all fun arcane => [true, false].all fun accept => talismanScenario arcane accept == some true

-- MON303–MON305 declare an actual target in the owner's graveyard. A
-- target that has left before resolution is no longer the same object.
private def memorialScenario (cap : Nat) (removed : Bool) : Option Bool := do
  let spell : CardDef :=
    { id := ⟨"simulation-recurring-graveyard-instant"⟩
      front := { name := "Test graveyard target instant", types := [.instant], cost := some {} } }
  let eligible := attack "Test eligible target on deck" 3 cap
  let expensive := attack "Test above-cap target" 3 (cap + 1)
  let nonAttack := action "Test non-attack target" cap .nop
  let (withSpell, source) ← placeInHand (table [spell, eligible, expensive, nonAttack]) payer spell
  let (withMatch, chosen) ← placeCard withSpell payer .graveyard eligible
  let (withLarge, tooMuch) ← placeCard withMatch payer .graveyard expensive
  let (withAction, wrongType) ← placeCard withLarge payer .graveyard nonAttack
  let (withOpponent, wrongOwner) ← placeCard withAction opponent .graveyard eligible
  let (ready, top) ← placeCard withOpponent payer .deck expensive
  let filter := { CardFilter.attackAction with maxCost := some cap }
  let valid (s : GameState) (id : ObjId) := s.locate id == some (.player payer .graveyard) &&
    (s.objectFace? id).any (cardFaceMatches filter)
  let paid ← if valid ready chosen then runActions ready [play source] else none
  let response ← if removed then (moveRuleObj paid chosen (.player payer .banished)).map Prod.fst else some paid
  let [layer] ← some (response.zone .stack) | none
  let info ← response.layerMeta.get? layer.n
  let reward := if valid response chosen then Effect.prim (.moveCard (.declared chosen) .deck .top true) else .nop
  let armed := { response with layerMeta := response.layerMeta.insert layer.n { info with triggerEffect := some reward } }
  let resolved ← runActions armed passBoth
  let deck := resolved.zone (.player payer .deck)
  return !valid ready tooMuch && !valid ready wrongType && !valid ready wrongOwner &&
    deck.getLast? == some top && deck.length == (if removed then 1 else 2) &&
    (removed || (deck.head?.bind resolved.cardDefOf?).any (·.id == eligible.id)) &&
    resolved.locate wrongOwner == some (.player opponent .graveyard) &&
    (resolved.poolOf payer).actionPoints == 3 && (resolved.poolOf payer).resources == 5

#guard [2, 1, 0].all fun cap => [true, false].all fun removed => memorialScenario cap removed == some true

end FabTest.MonGenericFinishSimulations
