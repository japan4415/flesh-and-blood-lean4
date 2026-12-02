module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Runeblade turn-wide grants -/

namespace FabTest.EleRunebladeTurnSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def material (talent : Talent) : CardDef :=
  { id := ⟨"simulation-runeblade-turn-grant-reveal"⟩
    front := { name := "Test talent material", types := [.action], supertypes := [.talent talent] } }

-- ELE065 increases each positive arcane event from a qualifying action
-- card, including the source action. Instant effects are unaffected.
private def wisp (fused shield selfTarget : Bool) : Option Bool := do
  let target := if selfTarget then payer else opponent
  let deal (amount : Nat) : Effect := .prim (.dealDamage .arcane (.seated target) (.const amount))
  let spell (name : String) (kind : CardType) (body : Effect) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [kind], keywords := [.goAgain], defense := some 2,
                 playEffect := some { body } } }
  let source ← FabCards.throughEleDB.find? ⟨"ELE_065_Y"⟩
  let multi := spell "Test multiple arcane events" .action (.seqL [deal 1, deal 0, deal 1])
  let quick := spell "Test ineligible arcane instant" .instant (deal 1)
  let lightning := material .lightning
  let (holding, id) ← placeInHand (board [source, multi, quick, lightning]) payer source
  let (withProof, proof) ← placeInHand holding payer lightning
  let (withMulti, next) ← placeInHand withProof payer multi
  let (withInstant, response) ← placeInHand withMulti payer quick
  let (ready, later) ← placeInHand withInstant payer multi
  let shielded := if shield then (execPrim ready target id []
    (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1 else ready
  let declared ← runActions shielded [play id, ⟨.player payer, .pickHeroTarget target⟩, ⟨.player payer, .pickMay fused⟩]
  let paid ← if fused then runActions declared [⟨.player payer, .pickHandCostCard proof⟩] else some declared
  let origin ← (paid.zone .stack).head?
  let info ← paid.layerMeta.get? origin.n
  let first ← runActions paid passBoth
  let resolve (state : GameState) (id : ObjId) :
      Option (GameState × List Nat) := do
    let paid ← runActions state [play id]
    let layer ← (paid.zone .stack).head?
    let resolved ← runActions paid passBoth
    let amounts := (resolved.arcaneDamageThisTurn.filter (·.source == layer)).map (·.amount)
    return (resolved, amounts)
  let (withResponse, instantAmounts) ← resolve first response
  let (sameTurn, multiple) ← resolve withResponse next
  let laterTurn := { sameTurn.finishTurnEffects with turn := sameTurn.turn + 1 }
  let (finished, laterMultiple) ← resolve laterTurn later
  let actual := (if fused then 2 else 1) - (if shield then 1 else 0)
  return info.additionalCostPaid == fused && first.arcaneDamageFrom origin == actual &&
    instantAmounts == [1] && multiple == (if fused then [2, 2] else [1, 1]) && laterMultiple == [1, 1] &&
    finished.lifeOf target == 27 - Int.ofNat (actual + if fused then 4 else 2)

#guard [true, false].all fun fused => [true, false].all fun shield =>
  [true, false].all fun target => wisp fused shield target == some true

-- ELE066 checks the on-hit comparison against the card's own base
-- power. The fused power grant also applies to a weapon attack.
private def force (fused weaponFirst boosted blockFirst : Bool) : Option Bool := do
  let spell ← FabCards.throughEleDB.find? ⟨"ELE_066_B"⟩
  let earth := material .earth
  let strike : CardDef :=
    { id := ⟨"simulation-turn-boosted-attacks-draw-threat"⟩
      front := { name := "Test attack action with printed power", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1 }, power := some 2, defense := some 8 } }
  let weapon : CardDef :=
    { id := ⟨"simulation-turn-boosted-weapon-exclusion"⟩
      front := { name := "Test weapon consuming the power grant", types := [.weapon], subtypes := [.oneHanded],
                 power := some 2,
                 abilities := [.activated .action false {} [] none false { body := .prim .weaponAttack }] } }
  let (armed, weaponId) ← placeCard (board [spell, earth, strike, weapon]) payer .weapon weapon
  let (withSpell, source) ← placeInHand armed payer spell
  let (withEarth, proof) ← placeInHand withSpell payer earth
  let (withFirst, first) ← placeInHand withEarth payer strike
  let (withSecond, second) ← placeInHand withFirst payer strike
  let (withLast, third) ← placeInHand withSecond payer strike
  let (withWall, wall) ← placeInHand withLast opponent strike
  let ready ← [earth, earth, earth].foldlM (fun state card => (placeCard state payer .deck card).map Prod.fst) withWall
  let (paid, _) ← playSingleFusion ready payer source proof fused
  let prepared ← runActions paid passBoth
  let observe (state : GameState) (attack : Action) (extra block : Bool) :
      Option (GameState × Nat × Bool) := do
    let attacking ← runActions state (attack :: passBoth)
    let link ← attacking.combat.bind CombatChain.activeLink?
    let live ← link.attack
    let ramped := if extra then applyChainLinkMod attacking payer live [] .self_ (.addPower (.const 1)) .thisChainLink
      else attacking
    let defending ← runActions ramped passBoth
    let incoming ← defending.combat.bind CombatChain.activeLink?
    let blocks := if block then [Action.mk (.player opponent) (.defendCard wall)] else []
    let damaged ← runActions defending (blocks ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
    let hit ← damaged.combat.bind CombatChain.activeLink?
    let qualifies := hit.hit && incoming.attackLki.types.contains .action && state.turn == ready.turn
    let resolved ← if qualifies then do
        let [trigger] ← some damaged.pendingTriggers | none
        runActions damaged
          ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
      else if damaged.pendingTriggers.isEmpty then some damaged else none
    let close ← runActions resolved (passBoth ++ passBoth)
    let draw := (resolved.zone (.player payer .deck)).length < (damaged.zone (.player payer .deck)).length
    return (close, linkAttackPower defending incoming, draw)
  let primary := if weaponFirst then (⟨.player payer, .attackWeapon weaponId⟩ : Action) else play first
  let (afterFirst, firstPower, drawnFirst) ← observe prepared primary boosted blockFirst
  let (afterSecond, secondPower, drawnSecond) ← observe afterFirst (play second) true false
  let nextTurn := { afterSecond.finishTurnEffects with turn := afterSecond.turn + 1 }
  let (finished, thirdPower, drawnThird) ← observe nextTurn (play third) true false
  return firstPower == 2 + (if fused then 1 else 0) + (if boosted then 1 else 0) &&
    drawnFirst == (!weaponFirst && !blockFirst && (boosted || fused)) && drawnSecond && !drawnThird &&
    secondPower == 3 && thirdPower == 3 &&
    (finished.zone (.player payer .deck)).length == (if drawnFirst then 1 else 2)

#guard [true, false].all fun fused => [true, false].all fun weaponFirst =>
  [true, false].all fun boosted => [true, false].all fun block =>
    force fused weaponFirst boosted block == some true

-- A simultaneous hit ability can raise the attack before the draw resolves.
private def forceOrdered (buffResolvesFirst : Bool) : Option Bool := do
  let spell ← FabCards.throughEleDB.find? ⟨"ELE_066_B"⟩
  let strike : CardDef :=
    { id := ⟨"simulation-force-of-nature-on-hit-buff"⟩
      front :=
        { name := "Test strike with its own hit buff", types := [.action], subtypes := [.attack]
          cost := some { actionPoints := 1 }, power := some 2
          abilities := [.triggered .onHit false none none {
            body := .grant .self_ (.addPower (.const 1)) .thisChainLink }] } }
  let witness := material .earth
  let (withSpell, base) ← placeInHand (board [spell, strike, witness]) payer spell
  let (withAttack, id) ← placeInHand withSpell payer strike
  let (ready, _) ← placeCard withAttack payer .deck witness
  let paid ← runActions ready [play base]
  let defending ← runActions paid (passBoth ++ [play id] ++ passBoth ++ passBoth)
  let (hit, _) ← (step 64 defending ⟨.player opponent, .defendDone⟩).toOption
  let damaged ← runActions hit (passBoth ++ passBoth)
  let link ← damaged.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let buff ← damaged.pendingTriggers.find? (·.source == attack)
  let draw ← damaged.pendingTriggers.find? (·.source != attack)
  let pick := fun t : PendingTrigger => Action.mk (.player payer) (.pickTrigger t.id)
  let order := if buffResolvesFirst then [pick draw, pick buff] else [pick buff, pick draw]
  let finished ← runActions damaged
    ([⟨.player payer, .pickTriggerStart payer⟩] ++ order ++ passBoth ++ passBoth)
  return damaged.pendingTriggers.length == 2 && linkAttackPower damaged link == 2 &&
    (finished.zone (.player payer .deck)).isEmpty == buffResolvesFirst

#guard [true, false].all fun buffFirst => forceOrdered buffFirst == some true

end FabTest.EleRunebladeTurnSimulations
