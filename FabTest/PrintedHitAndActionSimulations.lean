module

import FabCards.CRU
import FabCards.MON
import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.MON
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedHitAndActionSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, phase := .actionPhase
      active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let funded := ((s.setLife payer 30).setLife opponent 30).setPool payer
    { actionPoints := 5, resources := 12 }
  funded.setPool opponent { resources := 2 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def enterDefend (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (play id :: (passBoth ++ passBoth))

private def damage (s : GameState) (hit : Bool) : Option GameState :=
  let ready := if hit then s else (execPrim s opponent ⟨0⟩ [] (.preventDamageOnce .controller (.const 20))).1
  runActions ready (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveHit (s : GameState) : Option GameState := do
  let [hit] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger hit.id⟩] ++ passBoth)

private def hittingGoAgain (attack : CardDef) (hit : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board [attack]) payer attack
  let defending ← enterDefend s id
  let damaged ← damage defending hit
  let after ← if hit then resolveHit damaged else if damaged.pendingTriggers.isEmpty then some damaged else none
  let link ← after.combat.bind CombatChain.activeLink?
  let finished ← runActions after passBoth
  return link.hit == hit && linkHasKeyword after link .goAgain == hit &&
    (finished.poolOf payer).actionPoints == (if hit then 5 else 4)

#guard [FabCards.CRU.CRU_066_R, FabCards.CRU.CRU_067_Y, FabCards.CRU.CRU_068_B,
  FabCards.CRU.CRU_070_Y, FabCards.CRU.CRU_071_B].all fun card =>
  hittingGoAgain card true == some true && hittingGoAgain card false == some true

private def defenderHero : CardDef :=
  { id := ⟨"printed-hit-test-hero"⟩
    front := { name := "Hero fixture", types := [.hero], life := some 30
               abilities := [.static_ none .self_ (.addIntellect 1)] } }

private def sleepDart (attack : CardDef) (hit : Bool) : Option Bool := do
  let bow := FabCards.ARC.ARC_040
  let (s, _) ← placeCard (board [attack, bow, defenderHero]) payer .weapon bow
  let (s, hero) ← placeCard s opponent .hero defenderHero
  let (s, arrow) ← placeCard s payer .arsenal attack
  let defending ← enterDefend s arrow
  let finished ← damage defending hit
  let resolved ← if hit then resolveHit finished else some finished
  return (resolved.characteristics hero).any (·.abilitiesLost == hit) &&
    (resolved.characteristics hero).isSome

#guard [FabCards.CRU.CRU_132_R, FabCards.CRU.CRU_133_Y, FabCards.CRU.CRU_134_B].all fun arrow =>
  sleepDart arrow true == some true && sleepDart arrow false == some true

private def toSoul (attack : CardDef) (hit shield : Bool) : Option Bool := do
  let token := FabCards.MON.MON_104
  let (s, source) ← placeInHand (board [attack, token]) payer attack
  let defending ← enterDefend s source
  let damaged ← damage defending hit
  let after ← if hit then resolveHit damaged else if damaged.pendingTriggers.isEmpty then some damaged else none
  let link ← after.combat.bind CombatChain.activeLink?
  let soul := after.zone (.player payer .soul)
  return link.attackLki.name == attack.front.name && link.hit == hit &&
    soul.any (fun id => (after.cardDefOf? id).any (·.id == attack.id)) == hit &&
    controlledPermanentCount after payer token.id == (if hit && shield then 1 else 0)

#guard [FabCards.MON.MON_023_R, FabCards.MON.MON_024_Y, FabCards.MON.MON_025_B,
  FabCards.MON.MON_026_R, FabCards.MON.MON_027_Y, FabCards.MON.MON_028_B,
  FabCards.MON.MON_072_R, FabCards.MON.MON_073_Y, FabCards.MON.MON_074_B,
  FabCards.MON.MON_078_R, FabCards.MON.MON_079_Y, FabCards.MON.MON_080_B].all fun card =>
  toSoul card true false == some true && toSoul card false false == some true

#guard [FabCards.MON.MON_014_R, FabCards.MON.MON_015_Y, FabCards.MON.MON_016_B].all fun card =>
  toSoul card true true == some true && toSoul card false true == some true

private def chargedAttack (attack : CardDef) (charged goAgain : Bool) : Option Bool := do
  let (s, id) ← placeInHand (board [attack]) payer attack
  let paid := if charged then { s with chargedThisTurn := [payer] } else s
  let defending ← enterDefend paid id
  let link ← defending.combat.bind CombatChain.activeLink?
  let bonus := if charged && !goAgain then 3 else 0
  return linkHasKeyword defending link .goAgain == (charged && goAgain) &&
    linkAttackPower defending link == (attack.front.power.getD 0).toNat + bonus

#guard [FabCards.MON.MON_036_R, FabCards.MON.MON_037_Y, FabCards.MON.MON_038_B].all fun card =>
  chargedAttack card true true == some true && chargedAttack card false true == some true

#guard [FabCards.MON.MON_039_R, FabCards.MON.MON_040_Y, FabCards.MON.MON_041_B].all fun card =>
  chargedAttack card true false == some true && chargedAttack card false false == some true

private def bloodTribute (card : CardDef) (count : Nat) : Option Bool := do
  let filler := FabCards.MON.MON_072_R
  let (s, source) ← placeInHand (board [card, filler]) payer card
  let s ← (List.range 4).foldlM (fun s _ => (placeCard s payer .deck filler).map Prod.fst) s
  let deck := s.zone (.player payer .deck)
  let original ← deck[count]?
  let ready ← runActions s (play source :: passBoth)
  let choices := List.replicate count (⟨.player payer, .optPick false⟩ : Action)
  let finished ← runActions ready choices
  let [banished] ← some (finished.zone (.player payer .banished)) | none
  return finished.locate original == none &&
    (finished.cardDefOf? banished).any (·.id == filler.id) &&
    (finished.zone (.player payer .deck)).length == 3

#guard [(FabCards.MON.MON_215_R, 3), (FabCards.MON.MON_216_Y, 2), (FabCards.MON.MON_217_B, 1)].all
  fun (card, count) => bloodTribute card count == some true

private def nextCard (cost : Nat) (attack : Bool) : CardDef :=
  { id := ⟨"printed-hit-next-action" ++ toString cost ++ toString attack⟩
    front := {
      name := "Action fixture", types := [.action], subtypes := if attack then [.attack] else []
      cost := some { resources := cost, actionPoints := 1 }, power := if attack then some 2 else none } }

private def flash (card : CardDef) (floor : Nat) (attack : Bool) : Option Bool := do
  let candidate := nextCard floor attack
  let cheap := if floor == 0 then
      { nextCard 0 false with
        id := ⟨"printed-hit-next-action-fixture-instant"⟩
        front := { (nextCard 0 false).front with types := [.instant] } }
    else nextCard (floor - 1) false
  let (s, source) ← placeInHand (board [card, candidate, cheap]) payer card
  let (s, first) ← placeInHand s payer candidate
  let (s, second) ← placeInHand s payer candidate
  let (s, bypass) ← placeInHand s payer cheap
  let primed ← runActions s (play source :: passBoth)
  let preserved ← runActions primed (play bypass :: passBoth)
  let observe (s : GameState) (id : ObjId) : Option (GameState × Bool) := do
    if attack then
      let defending ← enterDefend s id
      let link ← defending.combat.bind CombatChain.activeLink?
      let finished ← damage defending true >>= fun hit => runActions hit passBoth
      return (finished, linkHasKeyword defending link .goAgain)
    else
      let paid ← runActions s [play id]
      let finished ← runActions paid passBoth
      return (finished, (paid.poolOf payer).actionPoints + 1 == (finished.poolOf payer).actionPoints)
  let (consumed, granted) ← observe preserved first
  let (_, repeated) ← observe consumed second
  return granted && !repeated

#guard [(FabCards.ELE.ELE_177_R, 0), (FabCards.ELE.ELE_178_Y, 1), (FabCards.ELE.ELE_179_B, 2)].all
  fun (card, floor) => flash card floor true == some true && flash card floor false == some true

private def frostFang (card : CardDef) (pay : Bool) : Option Bool := do
  let material := nextCard 0 false
  let (s, attack) ← placeInHand (board [card, material]) payer card
  let (s, discarded) ← placeInHand s opponent material
  let hit ← enterDefend s attack >>= fun defending => damage defending true
  let waiting ← resolveHit hit
  let answered ← runActions waiting [⟨.player opponent, .pickMay pay⟩]
  let discard : Action := ⟨.player opponent, .pickDiscardCard discarded⟩
  let after ← if (legalActions answered).contains discard then runActions answered [discard] else some answered
  return (after.zone (.player opponent .hand)).contains discarded == pay &&
    (after.poolOf opponent).resources == (if pay then 0 else 2)

#guard [FabCards.ELE.ELE_148_R, FabCards.ELE.ELE_149_Y, FabCards.ELE.ELE_150_B].all fun card =>
  frostFang card true == some true && frostFang card false == some true

end FabTest.PrintedHitAndActionSimulations
