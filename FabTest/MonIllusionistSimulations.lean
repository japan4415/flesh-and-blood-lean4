module

import FabTest.CruSimulationFixtures
import FabCards.MON
meta import FabTest.CruSimulationFixtures
meta import FabCards.MON

/-! # Monarch Illusionist rule simulations -/

namespace FabTest.MonIllusionistSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.MON

private def table (cards : List CardDef) : GameState :=
  let base : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 2
      turnOrder := [payer, opponent], active := some payer, phase := .actionPhase
      pending := [.priority payer 0] }
  ((base.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 3 }

private def shield : CardDef :=
  { id := ⟨"simulation-mandatory-shield"⟩
    front := { name := "Test ward aura", types := [.token], subtypes := [.aura]
               abilities := [.static_ none .self_ (.destroySelfToPreventDamage 1)] } }

-- MON092–MON094 create the selected variant's number of tokens on resolution.
-- MON104 consumes one token per point of damage prevented and ignores loss of life.
private def shieldScenario (count : Nat) (kind : DamageKind) : Option Bool := do
  let instant : CardDef :=
    { id := ⟨"simulation-create-shields"⟩
      front := { name := "Test ward creator", types := [.instant], cost := some { resources := 3 }
                 playEffect := some { body := .prim (.createToken .controller shield.id count) } } }
  let (ready, source) ← placeInHand (table [instant, shield]) payer instant
  let onStack ← runActions ready [⟨.player payer, .playCard source⟩]
  let resolved ← runActions onStack passBoth
  let lostLife := (execPrim resolved payer source [] (.loseLife .controller (.const 2))).1
  let zero := (applyDamageWithPrevention resolved payer kind 0).1
  let first := (applyDamageWithPrevention lostLife payer kind 1).1
  let second := (applyDamageWithPrevention first payer kind count).1
  let shields (state : GameState) := controlledPermanentCount state payer shield.id
  return shields onStack == 0 && shields resolved == count && shields zero == count &&
    shields lostLife == count && lostLife.lifeOf payer == 18 &&
    first.lifeOf payer == 18 && shields first == count - 1 &&
    second.lifeOf payer == 17 && shields second == 0 && second.lifeOf opponent == 20

#guard shieldScenario 3 .physical == some true
#guard shieldScenario 2 .arcane == some true
#guard shieldScenario 1 .physical == some true

private def herald (power : Int) (cost : Nat) (soul goAgain : Bool) : CardDef :=
  { id := ⟨"simulation-phantasm-attacker"⟩
    front := { name := "Test fragile attack", types := [.action], subtypes := [.attack]
               supertypes := [.class_ .illusionist], power := some power, defense := some 3
               cost := some { actionPoints := 1, resources := cost }
               keywords := [.phantasm] ++ (if goAgain then [.goAgain] else [])
               abilities := if soul then [.triggered .onHit false none none
                 { body := .prim (.moveCard .self_ .soul .top false) }] else [] } }

private def blocker (power defense : Int) (illusionist : Bool) : CardDef :=
  { id := ⟨"simulation-phantasm-blocker"⟩
    front := { name := "Test defending attack", types := [.action], subtypes := [.attack]
               supertypes := [.class_ (if illusionist then .illusionist else .brute)]
               power := some power, defense := some defense } }

private def playAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def finishDamage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveHit (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- MON026–MON028 move a successful attack into soul while retaining its chain link.
private def heraldSoulScenario (power : Int) (goAgain : Bool) : Option Bool := do
  let attack := herald power 1 true goAgain
  let wall := blocker 0 power false
  let (withAttack, id) ← placeInHand (table [attack, wall]) payer attack
  let (ready, wallId) ← placeInHand withAttack opponent wall
  let defending ← playAttack ready id
  let hit ← finishDamage defending
  let resolved ← resolveHit hit
  let finished ← runActions resolved passBoth
  let blocking ← runActions defending [⟨.player opponent, .defendCard wallId⟩]
  let stopped ← finishDamage blocking
  let [cardInSoul] ← some (finished.zone (.player payer .soul)) | none
  let link ← finished.combat.bind CombatChain.activeLink?
  return hit.lifeOf opponent == 20 - power && resolved.pendingTriggers.isEmpty &&
    (finished.cardDefOf? cardInSoul).any (·.id == attack.id) && link.hit &&
    (finished.poolOf payer).actionPoints == (if goAgain then 1 else 0) &&
    stopped.lifeOf opponent == 20 && stopped.pendingTriggers.isEmpty &&
    (stopped.zone (.player payer .soul)).isEmpty

#guard heraldSoulScenario 7 false == some true
#guard heraldSoulScenario 6 true == some true
#guard heraldSoulScenario 5 false == some true

-- MON098–MON103 compare the 6-power Phantasm threshold across the six variants.
-- A destroyed attack skips Go Again as well as damage.
private def fragileScenario (power : Int) (cost : Nat) (goAgain : Bool)
    (defenderPower : Int) (illusionist : Bool) : Option Bool := do
  let attack := herald power cost false goAgain
  let defense := blocker defenderPower 1 illusionist
  let (withAttack, id) ← placeInHand (table [attack, defense]) payer attack
  let (ready, blockId) ← placeInHand withAttack opponent defense
  let defending ← playAttack ready id
  let blocking ← runActions defending [⟨.player opponent, .defendCard blockId⟩]
  let stopped := defenderPower >= 6 && !illusionist
  let after ← if stopped then runActions blocking (⟨.player opponent, .defendDone⟩ :: passBoth) else do
    let damaged ← finishDamage blocking
    runActions damaged passBoth
  return if stopped then
    after.combat.isNone && after.lifeOf opponent == 20 && (after.poolOf payer).actionPoints == 0 &&
      (after.zone (.player payer .graveyard)).length == 1
    else after.lifeOf opponent == 21 - power &&
      (after.poolOf payer).actionPoints == (if goAgain then 1 else 0)

#guard fragileScenario 8 2 false 6 false == some true
#guard fragileScenario 7 2 false 5 false == some true
#guard fragileScenario 6 2 false 6 true == some true
#guard fragileScenario 5 1 true 6 false == some true
#guard fragileScenario 4 1 true 5 false == some true
#guard fragileScenario 3 1 true 6 true == some true

private def soulAttack (power : Int) (extraKeywords : List KeywordInst) (reward : Effect) : CardDef :=
  let base := herald power 2 false false
  let body := Effect.seqL [.prim (.moveCard .self_ .soul .top false), reward]
  { base with front := { base.front with
    keywords := .phantasm :: extraKeywords
    abilities := [.triggered .onHit false none none { body }] } }

private def attackInSoul (state : GameState) (attack : CardDef) : Bool :=
  match state.zone (.player payer .soul) with
  | [id] => (state.cardDefOf? id).any (·.id == attack.id)
  | _ => false

-- Supply a scenario's choice to the queued effect after the hit. The current
-- interpreter has dedicated target prompts for other trigger shapes (CR 6.6).
private def resolveHitWith (state : GameState) (reward : Effect) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  let bound := { trigger with effect := .seqL [trigger.effect, reward] }
  resolveHit { state with pendingTriggers := [bound] }

-- MON004 and MON023–MON025 exercise the one-card hand limit, a separate
-- equipment block, and a hit trigger that can also draw cards.
private def dominateScenario (attack : CardDef) (extraDraw : Nat) : Option Bool := do
  let power ← attack.front.power
  let wall := blocker 0 1 false
  let armor : CardDef :=
    { id := ⟨"simulation-dominate-armor"⟩
      front := { name := "Test equipment block", types := [.equipment], subtypes := [.chest]
                 defense := some 1 } }
  let (withAttack, id) ← placeInHand (table [attack, wall, armor]) payer attack
  let (firstHand, firstBlocker) ← placeInHand withAttack opponent wall
  let (secondHand, secondBlocker) ← placeInHand firstHand opponent wall
  let (equipped, gear) ← placeCard secondHand opponent .chest armor
  let (deck1, _) ← placeCard equipped payer .deck wall
  let (deck2, _) ← placeCard deck1 payer .deck wall
  let (ready, _) ← placeCard deck2 payer .deck wall
  let defending ← playAttack ready id
  let defend := fun card => (⟨.player opponent, .defendCard card⟩ : Action)
  let oneBlock ← runActions defending [defend firstBlocker]
  let bothKinds ← runActions oneBlock [defend gear]
  let hit ← finishDamage bothKinds
  let resolved ← resolveHit hit
  let link ← resolved.combat.bind CombatChain.activeLink?
  return (legalActions defending).contains (defend secondBlocker) &&
    !(legalActions oneBlock).contains (defend secondBlocker) &&
    (runActions oneBlock [defend secondBlocker]).isNone &&
    link.defendingFromHand.length == 1 && link.defending.length == 2 &&
    link.damageDealt == (power - 2).toNat && attackInSoul resolved attack &&
    (hit.zone (.player payer .hand)).isEmpty &&
    (resolved.zone (.player payer .hand)).length == extraDraw &&
    (resolved.zone (.player payer .deck)).length == 3 - extraDraw

#guard dominateScenario MON_004_Y 2 == some true
#guard dominateScenario MON_023_R 0 == some true
#guard dominateScenario MON_024_Y 0 == some true
#guard dominateScenario MON_025_B 0 == some true

-- MON008–MON010 apply the reduction to the live defending attack action,
-- then use its derived power to decide whether Phantasm closes the link.
private def triumphScenario (attack : CardDef) (defenderPower : Int) (illusionist : Bool := false) : Option Bool := do
  let power ← attack.front.power
  let defense := blocker defenderPower 1 illusionist
  let (withAttack, id) ← placeInHand (table [attack, defense]) payer attack
  let (ready, handBlocker) ← placeInHand withAttack opponent defense
  let defending ← playAttack ready id
  let block ← runActions defending [⟨.player opponent, .defendCard handBlocker⟩]
  let link ← block.combat.bind CombatChain.activeLink?
  let [onChain] ← some link.defending | none
  let closes := !illusionist && decide (defenderPower - 1 ≥ 6)
  let observed := (defending.characteristics handBlocker).bind (·.power) == some defenderPower &&
    (block.characteristics onChain).bind (·.power) == some (defenderPower - 1) &&
    (block.characteristics onChain).bind (·.defense) == some 1 &&
    phantasmTriggered block link == closes
  if closes then
    let stopped ← runActions block (⟨.player opponent, .defendDone⟩ :: passBoth)
    return observed && stopped.combat.isNone && stopped.lifeOf opponent == 20 &&
      (stopped.zone (.player payer .soul)).isEmpty
  else
    let hit ← finishDamage block
    let resolved ← resolveHit hit
    return observed && hit.lifeOf opponent == 21 - power && attackInSoul resolved attack

#guard triumphScenario MON_008_R 6 == some true
#guard triumphScenario MON_009_Y 7 == some true
#guard triumphScenario MON_010_B 6 == some true
#guard triumphScenario MON_010_B 7 true == some true

-- MON014–MON016 mint one ward on a hit, even when the attack leaves the chain.
private def protectionScenario (power : Int) : Option Bool := do
  let attack := soulAttack power [] (.prim (.createToken .controller shield.id 1))
  let wall := blocker 0 power false
  let (holding, id) ← placeInHand (table [attack, shield, wall]) payer attack
  let (ready, wallId) ← placeInHand holding opponent wall
  let defending ← playAttack ready id
  let hit ← finishDamage defending
  let resolved ← resolveHit hit
  let (covered, _) := applyDamageWithPrevention resolved payer .arcane 2
  let blocking ← runActions defending [⟨.player opponent, .defendCard wallId⟩]
  let stopped ← finishDamage blocking
  let wards (state : GameState) := controlledPermanentCount state payer shield.id
  return wards hit == 0 && wards resolved == 1 && attackInSoul resolved attack &&
    resolved.combat.isSome && covered.lifeOf payer == 19 && wards covered == 0 &&
    stopped.lifeOf opponent == 20 && stopped.pendingTriggers.isEmpty && wards stopped == 0

#guard protectionScenario 7 == some true
#guard protectionScenario 6 == some true
#guard protectionScenario 5 == some true

-- MON017–MON019 deal arcane damage to the declared hero, which can be the attacker.
private def ravagesScenario (power : Int) (target : PlayerId) (prevent : Bool) : Option Bool := do
  let attack := soulAttack power [] .nop
  let (ready, id) ← placeInHand (table [attack]) payer attack
  let defending ← playAttack ready id
  let hit ← finishDamage defending
  let unbound : Effect := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))
  let reward ← if hit.turnOrder.contains target then unbound.bindHeroTarget target else none
  let warded := if prevent then (execPrim hit target id []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else hit
  let resolved ← resolveHitWith warded reward
  let arcaneLoss (player : PlayerId) := if !prevent && target == player then 1 else 0
  return hit.lifeOf opponent == 20 - power && hit.lifeOf payer == 20 &&
    resolved.lifeOf opponent == 20 - power - arcaneLoss opponent &&
    resolved.lifeOf payer == 20 - arcaneLoss payer && attackInSoul resolved attack

#guard ravagesScenario 7 opponent false == some true
#guard ravagesScenario 6 payer false == some true
#guard ravagesScenario 5 opponent true == some true

-- MON020–MON022 recover at most one eligible graveyard card. Even when the
-- optional move is declined, the attacking card's Soul move still resolves.
private def rebirthScenario (attack : CardDef) (chooseSecond accept : Bool) : Option Bool := do
  let recoverable := { herald 4 1 false false with id := ⟨"simulation-graveyard-phantasm"⟩ }
  let alternative := { herald 2 1 false false with id := ⟨"simulation-other-graveyard-phantasm"⟩ }
  let ordinary := blocker 6 2 false
  let (withEligible, first) ←
    placeCard (table [attack, recoverable, alternative, ordinary]) payer .graveyard recoverable
  let (withBoth, second) ← placeCard withEligible payer .graveyard alternative
  let (withOrdinary, unsuitable) ← placeCard withBoth payer .graveyard ordinary
  let (withRival, rival) ← placeCard withOrdinary opponent .graveyard recoverable
  let (before, originalTop) ← placeCard withRival payer .deck ordinary
  let (ready, source) ← placeInHand before payer attack
  let defending ← playAttack ready source
  let hit ← finishDamage defending
  let chosen := if chooseSecond then second else first
  let untouched := if chooseSecond then first else second
  let choosing ← resolveHit hit
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let choices := legalActions choosing
  let selected ← if accept then runActions choosing [pick (some chosen)] else some choosing
  let resolved ← runActions selected [pick none]
  let deck := resolved.zone (.player payer .deck)
  let top ← deck.head?
  let expected := if chooseSecond then alternative else recoverable
  return choices.contains (pick (some first)) && choices.contains (pick (some second)) &&
    !choices.contains (pick (some unsuitable)) && !choices.contains (pick (some rival)) &&
    (runActions choosing [pick (some unsuitable)]).isNone &&
    attackInSoul choosing attack &&
    attackInSoul resolved attack && deck.length == (if accept then 2 else 1) &&
    (if accept then (resolved.cardDefOf? top).any (·.id == expected.id) && deck[1]? == some originalTop
     else top == originalTop) &&
    (resolved.zone (.player payer .graveyard)).contains chosen == !accept &&
    (resolved.zone (.player payer .graveyard)).contains untouched &&
    (resolved.zone (.player opponent .graveyard)) == [rival]

#guard rebirthScenario MON_020_R false true == some true
#guard rebirthScenario MON_021_Y false false == some true
#guard rebirthScenario MON_022_B true true == some true

-- MON007 follows current Oracle text, restricting the defending hero from resolution through
-- the end of their next turn, regardless of the permission that would allow a banished play.
private def judgmentScenario (prevent : Bool) : Option Bool := do
  let attack := MON_007_Y
  let specialty := [Supertype.talent .light, .class_ .illusionist]
  let specialist (name : String) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.hero], supertypes := specialty } }
  let legal := fun name => decide (CardAllowedForHero ⟨[attack]⟩ (specialist name) attack.id)
  let spell : CardDef :=
    { id := ⟨"simulation-banish-window-instant"⟩
      front := { name := "Test response", types := [.instant], cost := some {}
                 abilities := [.static_ none .self_ .playableFromBanished] } }
  let rune : CardDef :=
    { id := ⟨"simulation-judgment-rune-gate"⟩
      front := { name := "Test free Rune Gate", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1 }, keywords := [.runeGate], power := some 1 } }
  let (holding, source) ← placeInHand (table [attack, spell, rune]) payer attack
  let (withFirst, first) ← placeCard holding opponent .banished spell
  let (withSecond, second) ← placeCard withFirst payer .banished spell
  let (withRune, runeCard) ← placeCard withSecond opponent .banished rune
  let (ready, other) ← placeInHand withRune opponent spell
  let guarding := if prevent then (execPrim ready opponent source []
    (.preventNextDamage .controller (.const 6) .thisTurn (some .physical))).1 else ready
  let defending ← playAttack guarding source
  let damaged ← finishDamage defending
  let resolved ← if prevent then some damaged else resolveHit damaged
  let (turnFinished, _) ← microStep { resolved with pending := [.endTurnFinish] }
  let next := { turnFinished with
    turn := turnFinished.turn + 1, active := some opponent, phase := .actionPhase
    combat := none, pending := [.priority opponent 0] }
  let next := next.setPool opponent { actionPoints := 1 }
  let withPermission := { next with activeEffects := next.activeEffects ++ [{
    id := next.nextTimestamp, source := first, controller := opponent, target := .obj first
    op := .allowBanishedPlayAsInstant 0, duration := .permanent, timestamp := ⟨next.nextTimestamp⟩ }] }
  let (expired, _) ← microStep { withPermission with phase := .endPhase, pending := [.endTurnFinish] }
  let action := ⟨.player opponent, .playCard first⟩
  return legal "Prism" && legal "Prism, Sculptor of Arc Light" && !legal "Other Hero" &&
    attackInSoul resolved attack == !prevent &&
    canPlayCard damaged opponent first && canPlayCard resolved opponent first == prevent &&
    canPlayCard resolved payer second && canPlayCard resolved opponent other &&
    canPlayFromBanished { next with phase := .startPhase } opponent first == prevent &&
    canPlayFromBanished { next with phase := .endPhase } opponent first == prevent &&
    canPlayFromBanished withPermission opponent first true == prevent &&
    (legalFrameActions withPermission).contains action == prevent &&
    ((step 64 withPermission action).toOption.isSome == prevent) &&
    canRuneGate next opponent runeCard && canPlayCard next opponent runeCard == prevent &&
    canPlayFromBanished expired opponent first true && canPlayFromBanished expired opponent runeCard

#guard judgmentScenario false == some true
#guard judgmentScenario true == some true

-- MON095–MON097 consume the pending power and Phantasm effects together on
-- the next attack action. Attach the class modifier to that same live link.
private def phantasmifyScenario (bonus : Int) (strongBlock : Bool) : Option Bool := do
  let attackBase := blocker 3 2 false
  let attack := { attackBase with front := { attackBase.front with
    cost := some { actionPoints := 1 }, keywords := [.goAgain] } }
  let wallBase := blocker (if strongBlock then 6 else 5) 1 false
  let wall := { wallBase with id := ⟨"simulation-transformed-attack-blocker"⟩ }
  let boost := Effect.seqL
    [.grant (.nextCardPlayed .attackAction) (.addPower (.const bonus)) .thisTurn,
     .grant (.nextCardPlayed .attackAction) (.grantKeyword .phantasm) .thisTurn]
  let spell : CardDef :=
    { id := ⟨"simulation-next-attack-enchantment"⟩
      front := { name := "Test next-attack modifier", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1, resources := 1 }
                 playEffect := some { body := boost } } }
  let utility : CardDef :=
    { id := ⟨"simulation-between-attacks-utility"⟩
      front := { name := "Test non-attack action", types := [.action], keywords := [.goAgain]
                 cost := some { actionPoints := 1 } } }
  let (withSpell, spellId) ← placeInHand (table [attack, wall, spell, utility]) payer spell
  let (withUtility, utilityId) ← placeInHand withSpell payer utility
  let (withFirst, first) ← placeInHand withUtility payer attack
  let (withSecond, second) ← placeInHand withFirst payer attack
  let (ready, blockId) ← placeInHand withSecond opponent wall
  let staged ← runActions ready (⟨.player payer, .playCard spellId⟩ :: passBoth)
  let unspent ← runActions staged (⟨.player payer, .playCard utilityId⟩ :: passBoth)
  let defending ← playAttack unspent first
  let link ← defending.combat.bind CombatChain.activeLink?
  let source ← link.attack
  let classEffect : ContinuousEffect :=
    { id := defending.nextTimestamp, source, controller := payer, target := .obj source
      op := .addSupertype (.class_ .illusionist), duration := .thisChainLink
      timestamp := ⟨defending.nextTimestamp⟩ }
  let adjusted := { defending with activeEffects := classEffect :: defending.activeEffects }
  let blocking ← runActions adjusted [⟨.player opponent, .defendCard blockId⟩]
  let finished ← if strongBlock then runActions blocking (⟨.player opponent, .defendDone⟩ :: passBoth)
    else do
      let damaged ← finishDamage blocking
      runActions damaged passBoth
  let funded := if strongBlock then finished.setPool payer { actionPoints := 1 } else finished
  let later ← playAttack funded second
  let next ← later.combat.bind CombatChain.activeLink?
  return staged.activeEffects.length == 2 && unspent.activeEffects.length == 2 &&
    defending.activeEffects.isEmpty && linkAttackPower adjusted link == 3 + bonus &&
    linkHasKeyword adjusted link .phantasm &&
    (adjusted.characteristics source).any (fun c => c.supertypes.contains (.class_ .illusionist) &&
      c.supertypes.contains (.class_ .brute)) &&
    finished.combat.isNone == strongBlock &&
    finished.lifeOf opponent == (if strongBlock then 20 else 18 - bonus) &&
    linkAttackPower later next == 3 && !linkHasKeyword later next .phantasm

#guard phantasmifyScenario 5 false == some true
#guard phantasmifyScenario 4 true == some true
#guard phantasmifyScenario 3 false == some true

private def destroyOnChain (state : GameState) (source victim : ObjId) : Option GameState :=
  let active := state.active.getD payer
  let ready := { state with pending :=
    [.run payer source false [] [.prim (.destroy (.declared victim))], .flushTriggers, .priority active 0] }
  ((advance 64 ready []).toOption).map Prod.fst

-- The first qualifying destruction is recorded even if the equipment is
-- installed later. An opponent's turn can offer payment but cannot grant AP.
private def footstepsDestructionScenario (installed activeTurn accept : Bool) : Option Bool := do
  let attack := herald 6 0 false false
  let base := table [MON_089, attack]
  let initial := { base with active := some (if activeTurn then payer else opponent) }
  let (withFirst, first) ← addObject initial .combatChain
    { kind := .card ⟨initial.nextId⟩ attack.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (withSecond, second) ← addObject withFirst .combatChain
    { kind := .card ⟨withFirst.nextId⟩ attack.id, owner := payer, controller := payer, timestamp := ⟨0⟩ } .top
  let (ready, source) ← if installed then placeCard withSecond payer .legs MON_089
    else some (withSecond, first)
  let firstLost ← destroyOnChain ready source first
  let answered ← if installed then do
    let prompt ← resolveSingleTrigger firstLost
    runActions prompt [⟨.player payer, .pickMay accept⟩]
    else some firstLost
  let (equipped, gear) ← if installed then some (answered, source)
    else placeCard answered payer .legs MON_089
  let secondLost ← destroyOnChain equipped gear second
  let offered := installed && accept
  return firstLost.pendingTriggers.length == (if installed then 1 else 0) &&
    secondLost.pendingTriggers.isEmpty && (secondLost.zone (.player payer .graveyard)).length == 2 &&
    (secondLost.poolOf payer).resources == (if offered then 2 else 3) &&
    (secondLost.poolOf payer).actionPoints == (if offered && activeTurn then 2 else 1)

#guard footstepsDestructionScenario true true true == some true
#guard footstepsDestructionScenario true true false == some true
#guard footstepsDestructionScenario true false true == some true
#guard footstepsDestructionScenario false true true == some true

-- Test the printed 0 defense, paid base defense, counter, and close-time
-- destruction by resolving the actual defend and combat-close triggers.
private def footstepsDefenseScenario (power : Int) (illusionist accept counter : Bool)
    (raisesPower : Bool := false) : Option Bool := do
  let face := (blocker power 2 illusionist).front
  let attack : CardDef :=
    { id := ⟨"simulation-footsteps-attack"⟩
      front := { face with cost := some { actionPoints := 1 } } }
  let initial := (table [MON_089, attack]).setPool opponent { resources := 1 }
  let (equipped, source) ← placeCard initial opponent .legs MON_089
  let prepared := if counter then updateSingleObject equipped source
    (fun gear => { gear with minusDefenseCounters := 1 }) else equipped
  let (ready, threat) ← placeInHand prepared payer attack
  let defending ← playAttack ready threat
  let selected ← runActions defending [⟨.player opponent, .defendCard source⟩]
  let queued ← runActions selected [⟨.player opponent, .defendDone⟩]
  let qualifiesImmediately := !illusionist && 6 ≤ power
  let payment ← if qualifiesImmediately then do
    let delayed ← queued.pendingTriggers.find? fun trigger =>
      match trigger.effect with | .onCombatClose _ => true | _ => false
    let defense ← queued.pendingTriggers.find? (·.id != delayed.id)
    runActions queued ([⟨.player payer, .pickTriggerStart opponent⟩,
      ⟨.player opponent, .pickTrigger delayed.id⟩, ⟨.player opponent, .pickTrigger defense.id⟩] ++ passBoth)
    else resolveSingleTrigger queued
  let paid ← runActions payment [⟨.player opponent, .pickMay accept⟩]
  let modifyPower (state : GameState) (amount : Int) : Option GameState :=
    let effect := Effect.grant (.obj .currentAttack) (.addPower (.const amount)) .thisChainLink
    let work := { state with pending := .run payer source false [] [effect] :: .flushTriggers :: state.pending }
    ((advance 64 work []).toOption).map Prod.fst
  let scheduled ← if raisesPower then do
    let boosted ← modifyPower paid 1
    let triggered ← resolveSingleTrigger boosted
    modifyPower triggered (-1)
    else if qualifiesImmediately then runActions paid passBoth else some paid
  let breaks := qualifiesImmediately || raisesPower
  let link ← scheduled.combat.bind CombatChain.activeLink?
  let damage ← runActions scheduled (passBoth ++ passBoth)
  let resolved ← runActions damage passBoth
  let work := { resolved with pending := [.combatStep .close source] }
  let (closing, _) ← (advance 64 work []).toOption
  let closed ← if breaks then resolveSingleTrigger closing else some closing
  let defense := if accept && !counter then 1 else 0
  return queued.pendingTriggers.length == (if qualifiesImmediately then 2 else 1) &&
    linkTotalDefense scheduled link == defense && damage.lifeOf opponent == 20 - power + Int.ofNat defense &&
    (scheduled.poolOf opponent).resources == (if accept then 0 else 1) &&
    scheduled.delayedTriggers.length == (if breaks then 1 else 0) &&
    resolved.locate source == some .combatChain && closed.combat.isNone &&
    (closed.zone (.player opponent .legs)).isEmpty == breaks &&
    (closed.zone (.player opponent .graveyard)).length == (if breaks then 1 else 0)

#guard footstepsDefenseScenario 5 false true false == some true
#guard footstepsDefenseScenario 6 false true false == some true
#guard footstepsDefenseScenario 7 true true true == some true
#guard footstepsDefenseScenario 5 false false false == some true
#guard footstepsDefenseScenario 5 false true false true == some true

end FabTest.MonIllusionistSimulations
