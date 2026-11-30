module

import FabCards.MPA
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AssassinContractSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.MPA

private def silver := FabCards.EVR.EVR_195
private def pox := FabCards.OUT.OUT_234
private def frailty := FabCards.OUT.OUT_235
private def inertia := FabCards.OUT.OUT_236
private def diseases := [pox, frailty, inertia]

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨silver :: (diseases ++ cards)⟩, turn := 4
      phase := .actionPhase, active := some payer, turnOrder := [payer, opponent]
      pending := [.priority payer 0] }
  let funded := (s.setLife payer 30).setLife opponent 30
  funded.setPool payer { resources := 12, actionPoints := 2 }

private def filler (supertype : Supertype := .generic) (color : ColorStrip := .yellow) : CardDef :=
  { id := ⟨"assassin-contract-filler"⟩
    front := {
      name := "Contract fixture", types := [.action], supertypes := [supertype]
      subtypes := [.attack], color := some color, power := some 2, defense := some 2
      cost := some { actionPoints := 1 } } }

private def defender (assassin : Bool) : CardDef :=
  { id := ⟨"assassin-contract-hero"⟩
    front := {
      name := "Hero fixture", types := [.hero], life := some 30
      supertypes := [.class_ (if assassin then .assassin else .warrior)] } }

private def declareAttack (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def advanceToHit (s : GameState) (block : Option ObjId := none) : Option GameState :=
  let defense := block.toList.map fun id => (⟨.player opponent, .defendCard id⟩ : Action)
  runActions s (defense ++ (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth)))

private def stackTriggers (s : GameState) : Option GameState :=
  runActions s (⟨.player payer, .pickTriggerStart payer⟩ ::
    s.pendingTriggers.map fun trigger => ⟨.player trigger.controller, .pickTrigger trigger.id⟩)

private def resolveTriggers (s : GameState) : Option GameState := do
  let stacked ← stackTriggers s
  runActions stacked (s.pendingTriggers.flatMap fun _ => passBoth)

private def banishReward (attack victim : CardDef) (infected fulfills : Bool) : Option Bool := do
  let start := board [attack, victim]
  let start := if infected then createTokens start opponent inertia.id 1 else start
  let (loaded, _) ← placeCard start opponent .deck victim
  let (ready, source) ← placeInHand loaded payer attack
  let hit ← declareAttack ready source >>= advanceToHit
  let banished ← resolveTriggers hit
  let [object] ← some (banished.zone (.player opponent .banished)) | none
  let cardMatches := (banished.obj? object).any (·.kind.cardId? == some victim.id)
  if fulfills then
    let awarded ← resolveTriggers banished
    return cardMatches && controlledPermanentCount awarded payer silver.id == 1 &&
      controlledPermanentCount awarded opponent silver.id == 0
  else
    return cardMatches && banished.pendingTriggers.isEmpty &&
      controlledPermanentCount banished payer silver.id == 0

#guard [MPA_033_R, MPA_034_Y, MPA_035_B].all fun card =>
  banishReward card (filler .generic) false true == some true &&
    banishReward card (filler (.class_ .assassin)) false false == some true &&
    banishReward card (filler (.talent .ice)) false false == some true

#guard [MPA_079_R, MPA_080_Y, MPA_081_B, MPA_096_R, MPA_097_Y, MPA_098_B].all fun card =>
  banishReward card (filler .generic) true true == some true &&
    banishReward card (filler .generic) false false == some true

private def hitContract (attack : CardDef) (assassin infected fulfills : Bool) : Option Bool := do
  let hero := defender assassin
  let start := board [attack, hero]
  let start := if infected then createTokens start opponent inertia.id 1 else start
  let (board, _) ← placeCard start opponent .hero hero
  let (ready, source) ← placeInHand board payer attack
  let hit ← declareAttack ready source >>= advanceToHit
  if fulfills then
    let rewarded ← resolveTriggers hit
    return controlledPermanentCount rewarded payer silver.id == 1 &&
      controlledPermanentCount rewarded opponent silver.id == 0
  else return hit.pendingTriggers.isEmpty

#guard hitContract MPA_089_B true false true == some true
#guard hitContract MPA_089_B false true false == some true

#guard [MPA_106_R, MPA_107_Y, MPA_108_B].all fun card =>
  hitContract card false true true == some true && hitContract card true false false == some true

private def previousHitContract : Option Bool := do
  let original := MPA_108_B
  let next := filler .generic
  let (ready, first) ← placeInHand (board [original, next]) payer original
  let (ready, second) ← placeInHand ready payer next
  let hit ← declareAttack ready first >>= advanceToHit
  let firstSource ← (hit.combat.bind CombatChain.activeLink?).bind (·.attack)
  let resolved ← runActions hit passBoth
  let infected := createTokens resolved opponent pox.id 1
  let later ← declareAttack infected second >>= advanceToHit
  let [trigger] ← some later.pendingTriggers | none
  let rewarded ← resolveTriggers later
  return trigger.source == firstSource && controlledPermanentCount rewarded payer silver.id == 1

#guard previousHitContract == some true

private def eradicate (blocked : Bool) : Option Bool := do
  let attack := FabCards.DYN.DYN_119_Y
  let victim := filler .generic
  let (ready, attacker) ← placeInHand (board [attack, victim]) payer attack
  let (ready, block) ← placeInHand ready opponent victim
  let ready ← (List.range 5).foldlM (fun s _ => (placeCard s opponent .deck victim).map Prod.fst) ready
  let hit ← declareAttack ready attacker >>= fun defending =>
    advanceToHit defending (if blocked then some block else none)
  let dealt := 30 - hit.lifeOf opponent
  let banished ← resolveTriggers hit
  let awarded ← resolveTriggers banished
  return dealt == (if blocked then 2 else 4) &&
    (awarded.zone (.player opponent .banished)).length == dealt &&
    controlledPermanentCount awarded payer silver.id == dealt

#guard eradicate false == some true
#guard eradicate true == some true

private def infectingReaction (reaction : CardDef) (tokens : List CardDef) (positive hit : Bool) :
    Option Bool := do
  let attack := filler (if positive then .class_ .assassin else .generic)
  let block : CardDef :=
    { id := ⟨"assassin-reaction-block"⟩
      front := { name := "Block fixture", types := [.action], defense := some 12 } }
  let (s, attacker) ← placeInHand (board [attack, block, reaction]) payer attack
  let (s, response) ← placeInHand s payer reaction
  let (s, defendedWith) ← placeInHand s opponent block
  let declared ← declareAttack s attacker
  let defended ← if hit then pure declared else
    runActions declared [⟨.player opponent, .defendCard defendedWith⟩]
  let reacting ← runActions defended (⟨.player opponent, .defendDone⟩ :: passBoth)
  let play : Action := ⟨.player payer, .playCard response⟩
  let allowed := (legalActions reacting).contains play
  if !positive then return !allowed
  let enhanced ← runActions reacting (play :: passBoth)
  let link ← enhanced.combat.bind CombatChain.activeLink?
  let damaged ← runActions enhanced passBoth
  if !hit then return damaged.pendingTriggers.isEmpty
  let rewarded ← resolveTriggers damaged
  let bonus := if reaction.id == MPA_031_B.id then 3 else 0
  return linkAttackPower enhanced link == 2 + bonus &&
    linkHasKeyword enhanced link .goAgain == (reaction.id != MPA_031_B.id) &&
    tokens.all (fun token => controlledPermanentCount rewarded opponent token.id == 1 &&
      controlledPermanentCount rewarded payer token.id == 0)

#guard infectingReaction MPA_031_B diseases true true == some true
#guard infectingReaction MPA_031_B diseases false true == some true
#guard infectingReaction MPA_031_B diseases true false == some true
#guard [(MPA_118_Y, inertia), (MPA_119_Y, pox), (MPA_120_Y, frailty)].all fun (reaction, token) =>
  infectingReaction reaction [token] true true == some true

private def seed (card token : CardDef) (protect : Bool) : Option Bool := do
  let mask := AMO_003
  let (start, id) ← placeInHand (board [card, mask]) payer card
  let (start, maskId) ← placeCard start payer .head mask
  let ready ← if protect then
    runActions start (⟨.player payer, .activateAbility maskId 0 none⟩ :: passBoth)
  else pure start
  let resolved ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  return controlledPermanentCount resolved payer token.id == (if protect then 0 else 1) &&
    controlledPermanentCount resolved opponent token.id == 1

#guard [(MPA_125_B, pox), (MPA_126_B, frailty), (MPA_127_B, inertia)].all fun (card, token) =>
  seed card token false == some true && seed card token true == some true

private def languidPace (onAttack : Bool) : Option Bool := do
  let card := AMO_025_B
  let other := filler .generic
  let (s, id) ← placeInHand (board [card, other]) (if onAttack then payer else opponent) card
  let (s, attacker) ← placeInHand s payer other
  let waiting ← if onAttack then runActions s (⟨.player payer, .playCard id⟩ :: passBoth)
    else do
      let declared ← declareAttack s attacker
      runActions declared [⟨.player opponent, .defendCard id⟩, ⟨.player opponent, .defendDone⟩]
  let resolved ← resolveTriggers waiting
  return controlledPermanentCount resolved payer inertia.id == 1 &&
    controlledPermanentCount resolved opponent inertia.id == 1

#guard languidPace true == some true
#guard languidPace false == some true

end FabTest.AssassinContractSimulations
