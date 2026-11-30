module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria next-arrow modifiers with dual Fusion -/

namespace FabTest.EleRangerArrowSupportSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def attack (name : String) (arrow : Bool) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if arrow then [.attack, .arrow] else [.attack]
               cost := some { actionPoints := 1 }, power := some 2, defense := some 5 } }

private def start (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def deal (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private inductive FusionChoice where
  | decline | separate | dual
  deriving BEq

-- ELE037 buffs the next arrow even after a non-arrow attack. The fused
-- bonus counts both the original combat damage and the extra hit effect.
private def iceStorm (choice : FusionChoice) (hits : Bool) : Option Bool := do
  let arrows : CardFilter := { subtypes := [.arrow] }
  let bonus := Effect.grant (.nextAttack arrows) (.addPower (.const 3)) .thisTurn
  let hit := Effect.grant (.nextAttack arrows)
    (.grantTrigger .onHit none (.prim (.dealDamage .physical (.seated opponent) (.const 1)))) .thisTurn
  let spell : CardDef :=
    { id := ⟨"simulation-dual-fusion-arrow-setup"⟩
      front := { name := "Test two-talent arrow setup", types := [.action], keywords := [.goAgain],
                 defense := some 2, cost := some { actionPoints := 1 },
                 playEffect := some { body := .seqL [bonus, .ifThen .additionalCostPaid hit .nop] } } }
  let bow : CardDef :=
    { id := ⟨"simulation-dual-fusion-arrow-bow"⟩
      front := { name := "Test bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }
  let frost : CardDef :=
    { id := ⟨"simulation-dual-fusion-arrow-frost"⟩
      front := { name := "Test frost token", types := [.token], subtypes := [.aura] } }
  let material (name : String) (tags : List Talent) : CardDef :=
    { id := ⟨name⟩, front := { name, types := [.action], supertypes := tags.map Supertype.talent } }
  let ice := material "Test Ice reveal" [.ice]
  let lightning := material "Test Lightning reveal" [.lightning]
  let dual := material "Test single Ice and Lightning reveal" [.ice, .lightning]
  let arrow := attack "Test arrow taking the bonus" true
  let attacker := attack "Test intervening non-arrow strike" false
  let (armed, _) ← placeCard (board [spell, bow, frost, ice, lightning, dual, arrow, attacker]) payer .weapon bow
  let (holding, source) ← placeInHand armed payer spell
  let (withIce, i) ← placeInHand holding payer ice
  let (withLightning, l) ← placeInHand withIce payer lightning
  let (withDual, d) ← placeInHand withLightning payer dual
  let (withArrow, first) ← placeCard withDual payer .arsenal arrow
  let (withNonArrow, before) ← placeInHand withArrow payer attacker
  let (ready, block) ← placeInHand withNonArrow opponent attacker
  let requirements := [Supertype.talent .ice, .talent .lightning]
  let selection := match choice with
    | .decline => []
    | .separate => [i, l]
    | .dual => [d]
  let fused := choice != .decline
  let (paid, _) ← playWithFusion ready payer source requirements true selection
  let resolved ← runActions paid passBoth
  let plain ← start resolved before
  let plainLink ← plain.combat.bind CombatChain.activeLink?
  let firstDamage ← deal plain
  let next ← runActions firstDamage (passBoth ++ passBoth)
  let buffed ← start next first
  let buffedLink ← buffed.combat.bind CombatChain.activeLink?
  let live ← buffedLink.attack
  let started ← if hits then some buffed else runActions buffed [⟨.player opponent, .defendCard block⟩]
  let secondDamage ← deal started
  let applied ← secondDamage.combat.bind CombatChain.activeLink?
  let onHit := fused && hits
  let (triggered, events) ← if onHit then do
    let [trigger] ← some secondDamage.pendingTriggers | none
    let passed ← runActions secondDamage [⟨.player payer, .pickTriggerStart payer⟩,
      ⟨.player payer, .pickTrigger trigger.id⟩, ⟨.player payer, .pass⟩]
    (step 64 passed ⟨.player opponent, .pass⟩).toOption
    else some (secondDamage, [])
  let secondary := events.foldl (fun total event => match event with
    | .damageDealt target .physical amount => if target == opponent then total + amount else total
    | _ => total) 0
  let reward := Frame.run payer live false []
    [.prim (.createToken (.seated opponent) frost.id (applied.damageDealt + secondary))]
  let (rewarded, _) ← if fused then (advance 64 { triggered with pending := reward :: triggered.pending } []).toOption
    else some (triggered, [])
  let turn ← runActions rewarded (passBoth ++ passBoth)
  let (loaded, second) ← placeCard turn payer .arsenal arrow
  let unmodified ← start loaded second
  let laterLink ← unmodified.combat.bind CombatChain.activeLink?
  let finished ← deal unmodified
  return (playWithFusion ready payer source requirements true [i]).isNone &&
    (resolved.poolOf payer).actionPoints == 3 && linkAttackPower plain plainLink == 2 &&
    linkAttackPower buffed buffedLink == 5 && linkAttackPower unmodified laterLink == 2 &&
    applied.damageDealt == (if hits then 5 else 0) && secondary == (if onHit then 1 else 0) &&
    (rewarded.zone (.player opponent .permanent)).length == (if onHit then 6 else 0) &&
    finished.pendingTriggers.isEmpty && finished.lifeOf opponent == 26 - (if hits then 5 else 0) -
      (if onHit then 1 else 0)

#guard [.decline, .separate, .dual].all fun choice => [true, false].all fun hits =>
  iceStorm choice hits == some true

end FabTest.EleRangerArrowSupportSimulations
