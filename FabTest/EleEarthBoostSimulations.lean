module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria Earth setup cards and next-attack boosts -/

namespace FabTest.EleEarthBoostSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 4 }

-- ELE122–ELE124 and ELE137–ELE139 grant one bonus. A weapon cannot
-- consume either form; Weave also skips action cards lacking its talents.
private def boost (amount : Int) (weave fused elemental : Bool) : Option Bool := do
  let strike (name : String) (tag : Talent) : CardDef :=
    { id := ⟨name⟩
      front := { name, types := [.action], subtypes := [.attack], power := some 2,
                 cost := some { actionPoints := 1 }, supertypes := [.talent tag] } }
  let matching := strike "Test Earth or Elemental action" (if elemental then .elemental else .earth)
  let skip := strike "Test Ice action" .ice
  let filter := if weave then { CardFilter.attackAction with nameIn := [matching.front.name] }
    else .attackAction
  let cost := if weave then 0 else 2
  let effect := Effect.grant (.nextCardPlayed filter) (.addPower (.const amount)) .thisTurn
  let spell : CardDef :=
    { id := ⟨"simulation-earth-next-card-buff"⟩
      front := { name := "Test Earth setup", types := [.action], keywords := [.goAgain], defense := some 2,
                 cost := some { resources := cost, actionPoints := 1 }, playEffect := some { body := effect } } }
  let reveal : CardDef :=
    { id := ⟨"simulation-earth-attack-reveal-material"⟩
      front := { name := "Test selected Earth reveal", types := [.action], supertypes := [.talent .earth] } }
  let sword : CardDef :=
    { id := ⟨"simulation-earth-next-card-excluded-weapon"⟩
      front := { name := "Test excluded weapon", types := [.weapon], subtypes := [.oneHanded], power := some 2,
                 supertypes := matching.front.supertypes,
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let (armed, weapon) ← placeCard (board [matching, skip, spell, reveal, sword]) payer .weapon sword
  let (holding, id) ← placeInHand armed payer spell
  let (withProof, e) ← placeInHand holding payer reveal
  let (withWrong, wrong) ← placeInHand withProof payer skip
  let (withTarget, first) ← placeInHand withWrong payer matching
  let (ready, second) ← placeInHand withTarget payer matching
  let play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
  let prepared ← runActions ready (play id :: passBoth)
  let observe (paid : GameState) : Option (GameState × Nat) := do
    let defending ← runActions paid (passBoth ++ passBoth)
    let link ← defending.combat.bind CombatChain.activeLink?
    let done ← runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
    return (done, linkAttackPower defending link)
  let weaponPaid ← runActions prepared [⟨.player payer, .attackWeapon weapon⟩]
  let (afterWeapon, swordPower) ← observe weaponPaid
  let (primed, wrongPower) ← if weave then do
    let paid ← runActions afterWeapon [play wrong]
    observe paid
    else some (afterWeapon, 0)
  let (paid, _) ← playWithFusion primed payer first [.talent .earth] true (if fused then [e] else [])
  let layer ← (paid.zone .stack).head?
  let info ← paid.layerMeta.get? layer.n
  let enhanced := if weave && info.additionalCostPaid && primed.activeEffects.length == 1 && paid.activeEffects.isEmpty then
      { paid with layerMeta := paid.layerMeta.insert layer.n { info with attackPowerBonus := info.attackPowerBonus + 1 } }
    else paid
  let (used, firstPower) ← observe enhanced
  let (last, _) ← playWithFusion used payer second [.talent .earth] true (if fused then [e] else [])
  let (finished, secondPower) ← observe last
  let actual := amount + if weave && fused then 1 else 0
  return (prepared.poolOf payer).resources == 3 - cost && (prepared.poolOf payer).actionPoints == 4 &&
    swordPower == 2 && wrongPower == (if weave then 2 else 0) && afterWeapon.activeEffects.length == 1 &&
    primed.activeEffects.length == 1 && info.attackPowerBonus == amount && info.additionalCostPaid == fused &&
    used.activeEffects.isEmpty && firstPower == (2 + actual).toNat && secondPower == 2 &&
    finished.lifeOf opponent == 24 - actual - (if weave then 2 else 0)

#guard [3, 2, 1].all fun amount => [true, false].all fun fused => [true, false].all fun elemental =>
  boost amount true fused elemental == some true
#guard [5, 4, 3].all fun amount => [true, false].all fun fused =>
  boost amount false fused false == some true

end FabTest.EleEarthBoostSimulations
