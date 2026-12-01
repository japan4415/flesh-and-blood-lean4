module

import FabCards.MPA
import FabCards.OMN
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.OMN
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AssassinResolvingChoiceSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"choice-fixture-attack"⟩
    front := {
      name := "Fixture attack", supertypes := [.class_ .assassin], types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 4, defense := some 3 } }

private def instant : CardDef :=
  { id := ⟨"choice-fixture-instant"⟩
    front := { name := "Fixture instant", types := [.instant], cost := some { resources := 2 } } }

private def reaction : CardDef :=
  { id := ⟨"choice-fixture-reaction"⟩
    front := { name := "Fixture reaction", types := [.attackReaction],
               pitch := some 3, cost := some { resources := 2 } } }

private def board (cards : List CardDef) (players : Nat := 2) : GameState :=
  let config := if players == 2 then GameConfig.ccDuel else { format := .upf, mode := .upf players }
  let start : GameState := {
    config, cards := ⟨[attack, instant, reaction, OUT.OUT_234, OUT.OUT_235, OUT.OUT_236] ++ cards⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := allPlayers players,
    pending := [.priority payer 0] }
  let alive := start.turnOrder.foldl (fun state player => state.setLife player 25) start
  ((alive.setPool payer { actionPoints := 2, resources := 10 }).setPool opponent { resources := 10 })

private def cast (state : GameState) (card : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard card⟩ :: passBoth)

private def resolveOne (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  let passes := s.turnOrder.map (fun player => Action.mk (.player player) .pass)
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passes)

private def easy (card : CardDef) (amount : Nat) : Option Bool := do
  let (s, id) ← placeInHand (board [card]) payer attack
  let (s, spell) ← placeInHand s payer card
  let defending ← runActions s (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))
  let enabled ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let applied ← cast enabled spell
  let own := createTokens applied payer OUT.OUT_234.id 1
  let infected := createTokens own opponent OUT.OUT_235.id 1
  let [token] ← some (infected.zone (.player opponent .permanent)) | none
  let cured := (destroyObject infected token).1
  let link ← applied.combat.bind CombatChain.activeLink?
  return linkAttackPower applied link == 4 && linkAttackPower own link == 4 &&
    linkAttackPower infected link == 4 + amount && linkAttackPower cured link == 4

#guard [(MPA.MPA_115_R, 3), (MPA.MPA_116_Y, 2), (MPA.MPA_117_B, 1)].all fun (card, amount) =>
  easy card amount == some true

private def carriers : Option Bool := do
  let card := MPA.MPA_065_B
  let fourth : PlayerId := ⟨3⟩
  let setup := board [card] 4
  let (s, lockbox) ← placeCard setup payer .permanent card
  let announced := queueContractCompletions s [({
    id := 0, source := lockbox, controller := payer, sourceLki := captureLki s lockbox payer,
    effect := .nop }, false)]
  let (waiting, _) ← (advance 64 { announced with pending := [.flushTriggers, .priority payer 0] } []).toOption
  let [first, second] ← some waiting.pendingTriggers | none
  let own (trigger : PendingTrigger) : Bool := trigger.source == lockbox && trigger.effect != .nop
  let reward := if own first then first else second
  let other := if own first then second else first
  let passes := setup.turnOrder.map (fun player => Action.mk (.player player) .pass)
  let chosen ← runActions waiting ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger reward.id⟩, ⟨.player payer, .pickTrigger other.id⟩] ++ passes ++ passes)
  let recipient ← runActions chosen [⟨.player payer, .pickMode 0⟩]
  let settled ← runActions recipient [⟨.player payer, .pickMode 2⟩]
  return (settled.locate lockbox).isNone && controlledPermanentCount settled fourth OUT.OUT_235.id == 1 &&
    (settled.zone (.player opponent .permanent)).isEmpty

#guard carriers == some true

private def beckoning : Option Bool := do
  let card := OMN.OMN_148_R
  let (s, id) ← placeInHand (board [card]) payer card
  let (s, one) ← placeInHand s payer instant
  let (s, two) ← placeInHand s payer instant
  let entered ← cast s id
  let prepared ← resolveOne entered
  let resources := (prepared.poolOf payer).resources
  let first ← cast prepared one
  let second ← cast first two
  let (cancelledBase, _) ← placeInHand (prepared.setPool payer {}) payer reaction
  let cancelled ← runActions cancelledBase [⟨.player payer, .playCard one⟩, ⟨.player payer, .cancelPlay⟩]
  return (modifiedCardPlayCost prepared opponent instant).resources == 2 &&
    (modifiedCardPlayCost prepared payer reaction).resources == 2 &&
    (first.poolOf payer).resources == resources - 1 &&
    (second.poolOf payer).resources == resources - 3 &&
    (modifiedCardPlayCost cancelled payer instant).resources == 1

#guard beckoning == some true

private def spike : Option Bool := do
  let card := MPA.MPA_028_R
  let (s, id) ← placeInHand (board [card]) payer card
  let (s, one) ← placeInHand s payer reaction
  let (s, two) ← placeInHand s payer reaction
  let entered ← cast s id
  let granted ← resolveOne entered
  let defending ← runActions granted passBoth
  let window ← runActions defending (⟨.player opponent, .defendDone⟩ :: passBoth)
  let resources := (window.poolOf payer).resources
  let first ← cast window one
  let second ← cast first two
  let closed := (closeCombatChainStep second).1
  return (modifiedCardPlayCost granted opponent reaction).resources == 1 &&
    (modifiedCardPlayCost first payer instant).resources == 2 &&
    (first.poolOf payer).resources == resources - 1 &&
    (second.poolOf payer).resources == resources - 2 &&
    (modifiedCardPlayCost closed payer reaction).resources == 2

#guard spike == some true

private def defenderReaction : CardDef :=
  { id := ⟨"choice-fixture-defense-reaction"⟩
    front := { name := "Fixture defense reaction", types := [.defenseReaction], defense := some 2 } }

private def recoveredAttack : CardDef :=
  { attack with id := ⟨"choice-fixture-two-cost-attack"⟩
                front := { attack.front with cost := some { actionPoints := 1, resources := 2 } } }

private def reconnaissance (card : CardDef) (lateDefense : Bool) (isUzuri : Bool) :
    Option (GameState × ObjId × ObjId) := do
  let hero := if isUzuri then OUT.Meta.OUT_002_meta else OUT.Meta.OUT_003_meta
  let start := board [card, hero, defenderReaction, recoveredAttack]
  let (s, heroId) ← placeCard start payer .hero hero
  let (s, recovering) ← placeCard s payer .graveyard recoveredAttack
  let (s, _) ← placeCard s payer .graveyard attack
  let (s, _) ← placeCard s payer .deck attack
  let (s, cardId) ← placeInHand s payer card
  let (s, blocker) ← placeInHand s opponent attack
  let (s, other) ← placeInHand s opponent (if lateDefense then defenderReaction else attack)
  let incoming ← runActions s (⟨.player payer, .playCard cardId⟩ :: (passBoth ++ passBoth))
  let one ← runActions incoming [⟨.player opponent, .defendCard blocker⟩]
  let resolved ← if lateDefense then do
    let permitted ← runActions one (⟨.player opponent, .defendDone⟩ ::
      (passBoth ++ [⟨.player payer, .pass⟩]))
    if !permitted.pendingTriggers.isEmpty then none
    else runActions permitted (⟨.player opponent, .playCard other⟩ :: passBoth.reverse)
    else runActions one [⟨.player opponent, .defendCard other⟩, ⟨.player opponent, .defendDone⟩]
  return (resolved, heroId, recovering)

private def recoveredOnBottom (card : CardDef) (lateDefense : Bool) : Option Bool := do
  let (queued, hero, recovering) ← reconnaissance card lateDefense true
  let lostMoniker := (destroyObject queued hero).1
  let choice ← resolveOne lostMoniker
  let settled ← runActions choice [⟨.player payer, .pickShuffleCard (some recovering)⟩,
    ⟨.player payer, .pickShuffleCard none⟩]
  return (settled.zone (.player payer .deck)).getLast?.any fun id =>
    (settled.cardDefOf? id).any (·.id == recoveredAttack.id)

#guard recoveredOnBottom MPA.MPA_090_R false == some true
#guard recoveredOnBottom MPA.MPA_091_Y true == some true
#guard (reconnaissance MPA.MPA_092_B false false).any fun (s, _, _) => s.pendingTriggers.isEmpty

private def checksDefendersAgain : Option Bool := do
  let (queued, _, recovering) ← reconnaissance MPA.MPA_092_B false true
  let link ← queued.combat.bind CombatChain.activeLink?
  let [first, second] := link.defending | none
  let scrap := Zone.player opponent .graveyard
  let (departed, id) ← moveObj queued first scrap
  let reduced := queueCombatStateTriggers departed
  let skipped ← resolveOne reduced
  let (returned, defender) ← moveObj skipped id .combatChain
  let restored := queueCombatStateTriggers
    { returned with combat := returned.combat.map (fun chain =>
      chain.updateActiveLink (fun active => active.addDefender defender false false)) }
  let repeated := queueCombatStateTriggers restored
  return (reduced.zone .combatChain).contains second &&
    (skipped.zone (.player payer .graveyard)).contains recovering &&
    restored.pendingTriggers.length == 1 && repeated.pendingTriggers.length == 1

#guard checksDefendersAgain == some true

private def noRepeatOnLaterLink : Option Bool := do
  let (queued, _, _) ← reconnaissance MPA.MPA_092_B false true
  let choice ← resolveOne queued
  let settled ← runActions choice [⟨.player payer, .pickShuffleCard none⟩]
  let window ← runActions settled (passBoth ++ passBoth ++ passBoth)
  let (ready, attacker) ← placeInHand window payer attack
  let later ← runActions ready (⟨.player payer, .playCard attacker⟩ :: passBoth)
  let chain ← later.combat
  return chain.links.length == 2 && later.pendingTriggers.isEmpty &&
    chain.defendedThresholds.length == 1

#guard noRepeatOnLaterLink == some true

private def painful (pay : Bool) (banish : Bool) : Option Bool := do
  let card := MPA.MPA_023_R
  let (s, played) ← placeInHand (board [card]) payer card
  let (s, bottom) ← placeInHand s payer instant
  let (s, other) ← placeInHand s opponent attack
  let announced ← runActions s (⟨.player payer, .playCard played⟩ :: passBoth)
  let offered ← resolveOne announced
  let declared ← runActions offered [⟨.player payer, .pickMay pay⟩]
  let (settled, credited) ← if pay then do
    let defender ← runActions declared [⟨.player payer, .handToDeckPick bottom⟩]
    let answer ← runActions defender [⟨.player opponent, .pickMode (if banish then 0 else 1)⟩]
    if banish then do
      let selected ← runActions answer [⟨.player opponent, .pickShuffleCard (some other)⟩]
      let (resolved, events) ← (step 64 selected ⟨.player opponent, .pickShuffleCard none⟩).toOption
      let credited := events.any fun
        | .banished owner _ false (some player) => owner == opponent && player == payer
        | _ => false
      pure (resolved, credited)
    else some (answer, false)
    else some (declared, false)
  let link ← settled.combat.bind CombatChain.activeLink?
  return linkAttackPower settled link == (if pay && !banish then 7 else 3) &&
    (settled.zone (.player payer .deck)).length == (if pay then 1 else 0) &&
    (settled.zone (.player opponent .banished)).length == (if banish then 1 else 0) &&
    credited == banish

#guard painful false false == some true
#guard painful true false == some true
#guard painful true true == some true

end FabTest.AssassinResolvingChoiceSimulations
