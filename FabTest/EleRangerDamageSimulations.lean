module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Ranger effects spanning multiple chain links -/

namespace FabTest.EleRangerDamageSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private inductive Rider where
  | frost | shock | discard
  deriving BEq

private def board (cards : List CardDef) (funded : Bool) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  (((initial.setLife payer 30).setLife opponent 30).setPool payer
    { resources := 3, actionPoints := 3 }).setPool opponent { resources := if funded then 2 else 0 }

private def attack (name : String) (power : Int) (arrow : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if arrow then [.attack, .arrow] else [.attack]
               power := some power, defense := some 3
               cost := some { resources := if arrow then 1 else 0, actionPoints := 1 } } }

private def resolveTrigger (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- ELE044–ELE052 check the same-turn rider on the initial arrow and another
-- attack. Neither a fully blocked attack nor a later turn triggers the rider.
private def damageRider (power : Int) (rider : Rider) (fused hits funded accept : Bool) :
    Option Bool := do
  let talent := if rider == .shock then Talent.lightning else .ice
  let printings := match rider with
    | .frost => ["ELE_044_R", "ELE_045_Y", "ELE_046_B"]
    | .shock => ["ELE_047_R", "ELE_048_Y", "ELE_049_B"]
    | .discard => ["ELE_050_R", "ELE_051_Y", "ELE_052_B"]
  let id ← printings[(5 - power).toNat]?
  let arrow ← FabCards.throughEleDB.find? ⟨id⟩
  let followUp := attack "Test non-arrow qualifying for the rider" 3 false
  let bow : CardDef :=
    { id := ⟨"simulation-turn-damage-bow"⟩
      front := { name := "Test bow for turn damage", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let material : CardDef :=
    { id := ⟨"simulation-turn-damage-reveal"⟩
      front := { name := "Test reveal for damage rider", types := [.action], supertypes := [.talent talent] } }
  let token ← FabCards.throughEleDB.find? ⟨"ELE_111"⟩
  let wall : CardDef :=
    { id := ⟨"simulation-turn-damage-wall"⟩
      front := { name := "Test optional full block", types := [.action], defense := some 10 } }
  let (armed, _) ← placeCard (board [arrow, followUp, bow, material, token, wall] funded) payer .weapon bow
  let (loaded, source) ← placeCard armed payer .arsenal arrow
  let (holding, proof) ← placeInHand loaded payer material
  let (withNext, second) ← placeInHand holding payer followUp
  let (withLater, third) ← placeInHand withNext payer followUp
  let (withWall, afterArrow) ← placeInHand withLater opponent wall
  let (withSecondWall, afterFollowUp) ← placeInHand withWall opponent wall
  let (withDiscard, firstPayment) ← placeInHand withSecondWall opponent material
  let (ready, secondPayment) ← placeInHand withDiscard opponent material
  let (paid, _) ← playSingleFusion ready payer source proof fused
  let paidLayer ← (paid.zone .stack).head?
  let fusePaid := (paid.layerMeta.get? paidLayer.n).any (·.additionalCostPaid)
  let observes (current : GameState) (live : ObjId) (block : Option ObjId) (payment : ObjId) (extraDamage : Bool) :
      Option (GameState × Bool × Bool) := do
    let defending ← runActions current passBoth
    let canTrigger := fusePaid && current.turn == ready.turn
    let blocks := block.toList.map fun id => Action.mk (.player opponent) (.defendCard id)
    let result ← runActions defending (blocks ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
    let link ← result.combat.bind CombatChain.activeLink?
    let trigger := canTrigger && link.hit
    let resolved ← if trigger then resolveTrigger result else some result
    let answered ← match resolved.pending with
      | .chooseEffectPayment _ :: _ =>
        let pays := accept && (legalActions resolved).contains ⟨.player opponent, .pickMay true⟩
        runActions resolved [⟨.player opponent, .pickMay pays⟩]
      | _ => some resolved
    let afterTax ← match answered.pending with
      | .chooseDiscard .. :: _ => runActions answered [⟨.player opponent, .pickDiscardCard payment⟩]
      | _ => some answered
    let afterExtra ← if extraDamage && link.hit then do
        let damage := Frame.run payer live false [] [.prim (.dealDamage .physical (.seated opponent) (.const 1))]
        let (damaged, _) ← (advance 64 { afterTax with pending := damage :: .flushTriggers :: afterTax.pending } []).toOption
        if canTrigger && rider == .frost then resolveTrigger damaged else some damaged
      else some afterTax
    let finished ← runActions afterExtra (passBoth ++ passBoth)
    let origins := rider != .shock || result.pendingTriggers.all (·.damageOrigin == some (payer, live))
    return (finished, link.hit, origins && result.pendingTriggers.length == (if trigger then 1 else 0))
  let launched ← runActions paid passBoth
  let attacking ← resolveTrigger launched
  let firstLink ← (attacking.combat.bind CombatChain.activeLink?).bind (·.attack)
  let (afterFirst, firstHit, firstTriggers) ← observes attacking firstLink (if hits then none else some afterArrow) firstPayment false
  let follow ← runActions afterFirst (⟨.player payer, .playCard second⟩ :: passBoth)
  let secondLink ← (follow.combat.bind CombatChain.activeLink?).bind (·.attack)
  let (afterSecond, secondHit, secondTriggers) ← observes follow secondLink (if hits then none else some afterFollowUp) secondPayment (rider == .frost)
  let expired := { afterSecond with turn := ready.turn + 1 }
  let last ← runActions expired (⟨.player payer, .playCard third⟩ :: passBoth)
  let thirdLink ← (last.combat.bind CombatChain.activeLink?).bind (·.attack)
  let (finished, thirdHit, thirdTriggers) ← observes last thirdLink none firstPayment false
  let success := hits && fused
  let discarded := success && rider == .discard && !(funded && accept)
  let hand := finished.zone (.player opponent .hand)
  return fusePaid == fused && firstHit == hits && secondHit == hits && thirdHit &&
    firstTriggers && secondTriggers && thirdTriggers &&
    (afterFirst.zone (.player opponent .permanent)).length == (if success && rider == .frost then 1 else 0) &&
    (finished.zone (.player opponent .permanent)).length == (if success && rider == .frost then 3 else 0) &&
    (finished.poolOf opponent).resources == (if funded && !(success && rider == .discard && accept) then 2 else 0) &&
    !(hand.contains firstPayment) == discarded && !(hand.contains secondPayment) == discarded &&
    finished.lifeOf opponent == 27 - (if hits then power + 3 else 0) -
      (if success && rider == .shock then 2 else 0) - (if hits && rider == .frost then 1 else 0)

#guard [.frost, .shock, .discard].all fun rider => [5, 4, 3].all fun power =>
  [true, false].all fun fused => [true, false].all fun hits =>
    [true, false].all fun funded => [true, false].all fun accept =>
      damageRider power rider fused hits funded accept == some true

-- Buzz Bolt also watches weapon attacks. The attack proxy is the damage source,
-- and the weapon's inherited damage ability still observes the second event.
private def buzzBoltWeapon : Option Bool := do
  let arrow ← FabCards.throughEleDB.find? ⟨"ELE_049_B"⟩
  let blade : CardDef :=
    { id := ⟨"simulation-buzz-bolt-bow-attack"⟩
      front := { name := "Test bow with an attack ability", types := [.weapon], subtypes := [.bow, .twoHanded],
                 power := some 2, abilities := [
                   .activated .action true {} [] none false { body := .prim .weaponAttack },
                   .triggered (.onDealDamage 1 true) false none none {
                     body := .prim (.gainLife .controller (.const 1)) } ] } }
  let material : CardDef :=
    { id := ⟨"simulation-buzz-bolt-weapon-fusion"⟩
      front := { name := "Test Lightning Fusion card", types := [.action], supertypes := [.talent .lightning] } }
  let (armed, weapon) ← placeCard (board [arrow, blade, material] false) payer .weapon blade
  let (loaded, source) ← placeCard armed payer .arsenal arrow
  let (ready, proof) ← placeInHand loaded payer material
  let (paid, _) ← playSingleFusion ready payer source proof true
  let attacking ← runActions paid passBoth
  let prepared ← resolveTrigger attacking
  let defended ← runActions prepared passBoth
  let deal (state : GameState) := runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let first ← deal defended
  let rewarded ← resolveTrigger first
  let closed ← runActions rewarded (passBoth ++ passBoth)
  let next ← runActions closed (⟨.player payer, .attackWeapon weapon⟩ :: (passBoth ++ passBoth))
  let hit ← deal next
  let proxy ← (hit.combat.bind CombatChain.activeLink?).bind (·.attack)
  let bonus ← hit.pendingTriggers.find? (·.damageOrigin.isSome)
  let observed ← hit.pendingTriggers.find? (·.source == weapon)
  let stacked ← runActions hit [⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger observed.id⟩, ⟨.player payer, .pickTrigger bonus.id⟩]
  let after ← runActions stacked passBoth
  let [again] ← some after.pendingTriggers | none
  return bonus.damageOrigin == some (payer, proxy) && proxy != weapon &&
    again.source == weapon && hit.lifeOf opponent == 24 && after.lifeOf opponent == 23

#guard buzzBoltWeapon == some true

-- A combat hit under Stamp Authority suppresses the delayed Blizzard Bolt trigger.
-- A separate damage event from the same arrow is still observed.
private def blizzardBoltStamp : Option Bool := do
  let arrow ← FabCards.throughEleDB.find? ⟨"ELE_044_R"⟩
  let frostbite ← FabCards.throughEleDB.find? ⟨"ELE_111"⟩
  let stamp ← FabCards.throughEleDB.find? ⟨"CRU_028_B"⟩
  let bow : CardDef :=
    { id := ⟨"simulation-stamp-authority-arrow-bow"⟩
      front := { name := "Test bow for the Blizzard Bolt ruling", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let ice : CardDef :=
    { id := ⟨"simulation-stamp-authority-ice-payment"⟩
      front := { name := "Test Ice Fusion card", types := [.action], supertypes := [.talent .ice] } }
  let (withStamp, _) ← placeCard (board [arrow, frostbite, stamp, bow, ice] false) opponent .permanent stamp
  let (armed, _) ← placeCard withStamp payer .weapon bow
  let (loaded, source) ← placeCard armed payer .arsenal arrow
  let (ready, proof) ← placeInHand loaded payer ice
  let (paid, _) ← playSingleFusion ready payer source proof true
  let launching ← runActions paid passBoth
  let prepared ← resolveTrigger launching
  let defending ← runActions prepared passBoth
  let hit ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let link ← hit.combat.bind CombatChain.activeLink?
  let live ← link.attack
  let direct := Frame.run payer live false [] [.prim (.dealDamage .physical (.seated opponent) (.const 1))]
  let (damaged, _) ← (advance 64 { hit with pending := direct :: .flushTriggers :: hit.pending } []).toOption
  let completed ← resolveTrigger damaged
  return link.hit && hit.pendingTriggers.isEmpty && hit.lifeOf opponent == 25 &&
    damaged.pendingTriggers.length == 1 && completed.lifeOf opponent == 24 &&
    (completed.zone (.player opponent .permanent)).any fun id =>
      (completed.cardDefOf? id).any (·.id == frostbite.id)

#guard blizzardBoltStamp == some true

-- ELE059–ELE061 change proposed damage before prevention. Zero proposed
-- damage is still zero, and a direct effect is not a qualifying attack.
private def extraDamage (power : Int) (fused blocked shielded : Bool) : Option Bool := do
  let arrow := attack "Test replacement-triggering arrow" power true
  let thenAttack := attack "Test subsequent ordinary attack" 2 false
  let bow : CardDef :=
    { id := ⟨"simulation-damage-replacement-bow"⟩
      front := { name := "Test bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let lightning : CardDef :=
    { id := ⟨"simulation-damage-replacement-fusion"⟩
      front := { name := "Test Lightning material", types := [.action], supertypes := [.talent .lightning] } }
  let wallCard := attack "Test full block for replacement" 0 false
  let fullBlock := { wallCard with front := { wallCard.front with defense := some power } }
  let (armed, _) ← placeCard (board [bow, arrow, thenAttack, lightning, fullBlock] false) payer .weapon bow
  let (loaded, source) ← placeCard armed payer .arsenal arrow
  let (withProof, proof) ← placeInHand loaded payer lightning
  let (withSecond, second) ← placeInHand withProof payer thenAttack
  let (withThird, third) ← placeInHand withSecond payer thenAttack
  let (ready, wall) ← placeInHand withThird opponent fullBlock
  let (paid, _) ← playWithFusion ready payer source [.talent .lightning] true (if fused then [proof] else [])
  let origin ← (paid.zone .stack).head?
  let fusePaid := (paid.layerMeta.get? origin.n).any (·.additionalCostPaid)
  let observe (current : GameState) (block : Bool) (shield : Bool) :
      Option (GameState × Nat) := do
    let defending ← runActions current (passBoth ++ passBoth)
    let mods : List ReplacementEffect :=
      (if fusePaid && current.turn == ready.turn then
        [{ id := 0, source := origin, controller := payer, stage := .selfOrIdentity,
           action := .modifyDamage 1 }] else []) ++
      (if shield then [{ id := 1, source := wall, controller := opponent, stage := .prevention,
                         action := .shieldPrevent 1 (some .physical) }] else [])
    let blocks := if block then [Action.mk (.player opponent) (.defendCard wall)] else []
    let reaction ← runActions defending (blocks ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ [⟨.player payer, .pass⟩])
    let (waiting, _) ← applyFrame reaction ⟨.player opponent, .pass⟩
    let (damaged, _) ← (advance 64 { waiting with activeReplacements := mods } []).toOption
    let link ← damaged.combat.bind CombatChain.activeLink?
    let resolved ← runActions { damaged with activeReplacements := [] } (passBoth ++ passBoth)
    return (resolved, link.damageDealt)
  let (first, amount) ← observe paid blocked shielded
  let (direct, _) := applyDamageWithPrevention first opponent .physical 1
  let secondPaid ← runActions direct [⟨.player payer, .playCard second⟩]
  let (next, laterAmount) ← observe secondPaid false false
  let tomorrow := { next with turn := ready.turn + 1 }
  let thirdPaid ← runActions tomorrow [⟨.player payer, .playCard third⟩]
  let (finished, afterExpiry) ← observe thirdPaid false false
  return fusePaid == fused &&
    amount == (if blocked then 0 else (power + (if fused then 1 else 0) - (if shielded then 1 else 0)).toNat) &&
    direct.lifeOf opponent == first.lifeOf opponent - 1 &&
    laterAmount == (if fused then 3 else 2) && afterExpiry == 2 &&
    finished.lifeOf opponent == 27 - Int.ofNat (amount + laterAmount)

#guard [5, 4, 3].all fun power => [true, false].all fun fused =>
  [true, false].all fun blocked => [true, false].all fun shielded =>
    extraDamage power fused blocked shielded == some true

end FabTest.EleRangerDamageSimulations
