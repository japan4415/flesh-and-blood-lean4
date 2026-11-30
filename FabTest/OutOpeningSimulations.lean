module

import FabCards.ThroughOut
import FabTest.CruSimulationFixtures
meta import FabCards.ThroughOut
meta import FabTest.CruSimulationFixtures

namespace FabTest.OutOpeningSimulations

open Fab FabTest.CruSimulationFixtures

private def board (resources : Nat := 3) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := FabCards.throughOutDB, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources, actionPoints := 3 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def defendDone : Action := ⟨.player opponent, .defendDone⟩

private def linkPower (state : GameState) : Option Nat :=
  (state.combat.bind CombatChain.activeLink?).map (linkAttackPower state)

private def settleTrigger (state : GameState) : Option GameState := do
  if state.pendingTriggers.isEmpty then return state
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- A matching Stealth attack can be targeted; Back Stab also prevents the defending hero from reacting.
private def stealthReaction (attackId : CardId) (hasStealth preventsReactions : Bool) : Option Bool := do
  let attack ← FabCards.throughOutDB.find? attackId
  let edge ← FabCards.throughOutDB.find? ⟨"OUT_042_R"⟩
  let block ← FabCards.throughOutDB.find? ⟨"WTR_215_R"⟩
  let (holding, source) ← placeInHand (board) payer attack
  let (staged, boost) ← placeInHand holding payer edge
  let (ready, response) ← placeInHand staged opponent block
  let started ← runActions ready (play source :: passBoth)
  let triggered ← settleTrigger started
  let attacks ← runActions triggered passBoth
  let reactions ← runActions attacks (defendDone :: passBoth)
  let resolved ← if hasStealth then runActions reactions (play boost :: passBoth) else some reactions
  let defPriority ← runActions resolved [⟨.player payer, .pass⟩]
  let power := (attack.front.power.getD 0).toNat
  return (legalActions reactions).contains (play boost) == hasStealth &&
    linkPower resolved == some (power + if hasStealth then 3 else 0) &&
    (legalActions defPriority).contains ⟨.player opponent, .playCard response⟩ == !preventsReactions

#guard stealthReaction ⟨"OUT_015_R"⟩ true true == some true
#guard stealthReaction ⟨"OUT_027_R"⟩ true false == some true
#guard stealthReaction ⟨"OUT_219_R"⟩ false false == some true

-- Dominate permits the first hand defense and prevents a second one.
private def isolate : Option Bool := do
  let attack ← FabCards.throughOutDB.find? ⟨"OUT_027_R"⟩
  let block ← FabCards.throughOutDB.find? ⟨"OUT_219_R"⟩
  let (holding, source) ← placeInHand (board) payer attack
  let (first, a) ← placeInHand holding opponent block
  let (ready, b) ← placeInHand first opponent block
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  let assigned ← runActions defending [⟨.player opponent, .defendCard a⟩]
  return !(legalActions assigned).contains ⟨.player opponent, .defendCard b⟩

#guard isolate == some true

-- Spring Load checks the attacker's hand after paying to play the card.
private def spring (id : CardId) (hasOther : Bool) (bonus : Nat) : Option Bool := do
  let attack ← FabCards.throughOutDB.find? id
  let (holding, source) ← placeInHand (board) payer attack
  let ready ← if hasOther then (·.1) <$> placeInHand holding payer attack else some holding
  let started ← runActions ready (play source :: passBoth)
  let resolved ← settleTrigger started
  let attacking ← runActions resolved passBoth
  let power := (attack.front.power.getD 0).toNat
  return linkPower attacking == some (power + if hasOther then 0 else bonus)

#guard [(⟨"OUT_219_R"⟩, 3), (⟨"OUT_220_Y"⟩, 2), (⟨"OUT_221_B"⟩, 1)].all fun (id, bonus) =>
  [true, false].all fun hasOther => spring id hasOther bonus == some true

-- An unblocked hit creates a Ponder that waits for its controller's end phase.
private def ponder (block : Bool) : Option Bool := do
  let attack ← FabCards.throughOutDB.find? ⟨"OUT_204_R"⟩
  let draw ← FabCards.throughOutDB.find? ⟨"OUT_219_R"⟩
  let blocker ← FabCards.throughOutDB.find? ⟨"WTR_203_R"⟩
  let (deck, _) ← placeCard (board) payer .deck draw
  let (holding, source) ← placeInHand deck payer attack
  let (holding, a) ← placeInHand holding opponent blocker
  let (ready, b) ← placeInHand holding opponent blocker
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  -- Use two ordinary defending cards so the hit can be stopped without a defense reaction.
  let defendIds := if block then [a, b] else []
  let blocks := defendIds.map fun id => (⟨.player opponent, .defendCard id⟩ : Action)
  let damage ← runActions defending (blocks ++ [defendDone] ++ passBoth ++ passBoth)
  let hit ← settleTrigger damage
  let tokens (s : GameState) : List ObjId := (s.zone (.player payer .permanent)).filter fun id =>
    (s.cardDefOf? id).any (·.id == ⟨"DYN_244"⟩)
  let otherEnd := beginEndPhase hit opponent []
  let ownEnd := beginEndPhase hit payer []
  let (prepared, _) ← (advance 64 { ownEnd with pending := [.flushTriggers, .resolveStack] } []).toOption
  let done ← if block then some prepared else do
    let [trigger] ← some prepared.pendingTriggers | none
    runActions prepared [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  return (tokens hit).length == (if block then 0 else 1) && otherEnd.pendingTriggers.isEmpty &&
    (tokens done).isEmpty && (done.zone (.player payer .hand)).length == (if block then 0 else 1)

#guard [true, false].all fun block => ponder block == some true

-- The defending hero chooses a discard only when four or more cards remain in hand.
private def cutDown (handCount : Nat) : Option Bool := do
  let attack ← FabCards.throughOutDB.find? ⟨"OUT_201_R"⟩
  let spare ← FabCards.throughOutDB.find? ⟨"WTR_203_R"⟩
  let (start, source) ← placeInHand (board) payer attack
  let ready ← (List.replicate handCount spare).foldlM
    (fun state card => (·.1) <$> placeInHand state opponent card) start
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  let damage ← runActions defending (defendDone :: (passBoth ++ passBoth))
  let resolving ← settleTrigger damage
  if handCount < 4 then
    return (resolving.zone (.player opponent .hand)).length == handCount &&
      (resolving.zone (.player opponent .graveyard)).isEmpty
  else
    let (.chooseDiscard target 1 candidates _ _ :: _) ← some resolving.pending | none
    let selected ← candidates.head?
    let discarded ← runActions resolving [⟨.player opponent, .pickDiscardCard selected⟩]
    return target == opponent && candidates.length == handCount &&
      (discarded.zone (.player opponent .graveyard)).length == 1 &&
      (discarded.zone (.player opponent .hand)).length == handCount - 1

#guard [3, 4, 5].all fun count => cutDown count == some true

-- A Seeker opts using the remaining deck after its prevention shield is installed.
private def seeker (bottom : Bool) : Option Bool := do
  let equipment ← FabCards.throughOutDB.find? ⟨"OUT_175"⟩
  let first ← FabCards.throughOutDB.find? ⟨"OUT_219_R"⟩
  let second ← FabCards.throughOutDB.find? ⟨"WTR_203_R"⟩
  let (equipped, source) ← placeCard (board 1) payer .head equipment
  let (withLower, tail) ← placeCard equipped payer .deck second
  let (ready, top) ← placeCard withLower payer .deck first
  let activated ← runActions ready [⟨.player payer, .activateAbility source 0 none⟩]
  let choosing ← runActions activated passBoth
  let resolved ← runActions choosing [⟨.player payer, .optPick (!bottom) none⟩]
  let damage := (applyDamageWithPrevention resolved payer .physical 2).1
  let later := (applyDamageWithPrevention damage payer .arcane 1).1
  return activated.locate source == none && (activated.poolOf payer).resources == 0 &&
    (resolved.zone (.player payer .deck)).head? == some (if bottom then tail else top) &&
    damage.lifeOf payer == 29 && later.lifeOf payer == 28

#guard [true, false].all fun bottom => seeker bottom == some true

-- An empty-hand requirement is checked before Threadbare Tunic can be announced.
private def tunic (empty : Bool) : Option Bool := do
  let card ← FabCards.throughOutDB.find? ⟨"OUT_180"⟩
  let draw ← FabCards.throughOutDB.find? ⟨"OUT_219_R"⟩
  let (equipped, source) ← placeCard (board 0) payer .chest card
  let ready ← if empty then some equipped else (·.1) <$> placeInHand equipped payer draw
  let action : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let resolved ← if empty then runActions ready (action :: passBoth) else some ready
  return (legalActions ready).contains action == empty && (resolved.locate source).isNone == empty &&
    (resolved.poolOf payer).resources == (if empty then 1 else 0)

#guard [true, false].all fun empty => tunic empty == some true

end FabTest.OutOpeningSimulations
