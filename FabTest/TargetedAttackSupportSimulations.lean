module

import FabCards.MPA
import FabCards.MPW
import FabTest.CruSimulationFixtures
meta import FabCards.MPA
meta import FabCards.MPW
meta import FabTest.CruSimulationFixtures

namespace FabTest.TargetedAttackSupportSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.MPA FabCards.MPW

private def silver := FabCards.EVR.EVR_195
private def ordinary := FabCards.WTR.WTR_203_R
private def reaction := FabCards.WTR.WTR_206_R

private def assassin (contract : Bool) : CardDef :=
  { id := ⟨"attack-support-assassin"⟩
    front :=
      { name := "Assassin attack fixture", types := [.action], subtypes := [.attack],
        keywords := if contract then [.contract] else [], supertypes := [.class_ .assassin],
        cost := some { actionPoints := 1 }, power := some 2 } }

private def weapon (sword : Bool) : CardDef :=
  { id := ⟨"attack-support-weapon"⟩
    front :=
      { name := "Weapon fixture", types := [.weapon],
        subtypes := [.oneHanded, if sword then .sword else .dagger], power := some 2,
        abilities := [.activated .action false { actionPoints := 1 } [] none false { body := .prim .weaponAttack }] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨silver :: ordinary :: reaction :: cards⟩,
      turn := 4, phase := .actionPhase, active := some payer, turnOrder := [payer, opponent],
      pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 3 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩
private def swing (id : ObjId) : Action := ⟨.player payer, .attackWeapon id⟩

private def enterReactions (s : GameState) (attack : Action) : Option GameState :=
  runActions s ([attack] ++ passBoth ++ passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth)

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trig] := s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player trig.controller, .pickTrigger trig.id⟩] ++ passBoth)

private def expense (funded : Nat) : Option Bool := do
  let buff := MPA_030_Y
  let attacker := assassin false
  let (s, id) ← placeInHand (board [buff, attacker]) payer attacker
  let (s, response) ← placeInHand s payer buff
  let s := createTokens (createTokens s payer silver.id funded) opponent silver.id 2
  let s ← enterReactions s (play id)
  if funded < 2 then return !(legalActions s).contains (play response)
  let able := legalActions s
  let p0 := s.zone (.player payer .permanent)
  let [first, second] := p0 | none
  let chosen ← runActions s [play response, ⟨.player payer, .pickObjectTarget first⟩]
  let secondAllowed := (legalActions chosen).contains ⟨.player payer, .pickObjectTarget second⟩
  let completed ← runActions chosen (⟨.player payer, .pickObjectTarget second⟩ :: passBoth)
  let link ← completed.combat.bind CombatChain.activeLink?
  return able.contains (play response) && secondAllowed && linkAttackPower completed link == 7 &&
    controlledPermanentCount completed payer silver.id == 0 &&
    controlledPermanentCount completed opponent silver.id == 2

#guard expense 1 == some true
#guard expense 2 == some true

private def intel (buff : CardDef) (origin : ZoneKind) (contract : Bool) : Option Bool := do
  let attacker := assassin contract
  let (s, id) ← placeInHand (board [buff, attacker]) payer attacker
  let (s, response) ← placeInHand s payer buff
  let (s, choice) ← placeCard s opponent origin ordinary
  let live ← enterReactions s (play id)
  if !contract then return !(legalActions live).contains (play response)
  let enhanced ← runActions live (play response :: passBoth)
  let link ← enhanced.combat.bind CombatChain.activeLink?
  let afterDamage ← runActions enhanced passBoth
  let selected ← resolveTrigger afterDamage
  let result ← if origin == .deck then some selected else
    runActions selected [⟨.player opponent, .pickShuffleCard (some choice)⟩, ⟨.player opponent, .pickShuffleCard none⟩]
  return linkAttackPower enhanced link == 3 &&
    (result.zone (.player opponent origin)).isEmpty &&
    (result.zone (.player opponent .banished)).any fun id => (result.cardDefOf? id).any (·.id == ordinary.id)

#guard [(MPA_052_B, ZoneKind.deck), (MPA_053_Y, .arsenal), (MPA_054_R, .hand)].all fun (card, zone) =>
  intel card zone false == some true && intel card zone true == some true

private def top (weaponAttack : Bool) : Option Bool := do
  let sword := weapon true
  let (s, attacker) ← if weaponAttack then placeCard (board [sword, MPW_017]) payer .weapon sword
    else placeInHand (board [MPW_017]) payer ordinary
  let (s, equipment) ← placeCard s opponent .head MPW_017
  let (s, reward) ← placeCard s opponent .graveyard reaction
  let (s, _) ← placeCard s opponent .graveyard ordinary
  let action := if weaponAttack then swing attacker else play attacker
  let shown ← runActions s ([action] ++ passBoth ++ passBoth ++
    [⟨.player opponent, .defendCard equipment⟩, ⟨.player opponent, .defendDone⟩])
  if !weaponAttack then return shown.pendingTriggers.isEmpty
  let recovering ← resolveTrigger shown
  let answer : Action := ⟨.player opponent, .pickShuffleCard (some reward)⟩
  let finished ← runActions recovering [answer, ⟨.player opponent, .pickShuffleCard none⟩]
  return ((finished.zone (.player opponent .deck)).head?.bind finished.cardDefOf?).any (·.id == reaction.id) &&
    (finished.zone (.player opponent .graveyard)).length == 1

#guard top true == some true
#guard top false == some true

private def drive (buff : CardDef) (power : Int) (sword : Bool) : Option Bool := do
  let blade := weapon sword
  let (s, source) ← placeCard (board [buff, blade]) payer .weapon blade
  let (s, response) ← placeInHand s payer buff
  let live ← enterReactions s (swing source)
  if !sword then return !(legalActions live).contains (play response)
  let buffed ← runActions live (play response :: passBoth)
  let link ← buffed.combat.bind CombatChain.activeLink?
  let later := buffed.activeEffects.any fun effect =>
    effect.controller == payer && effect.target == .nextAttack swordAttack && effect.op == .addPower power
  return linkHasKeyword buffed link .goAgain && later && linkAttackPower buffed link == 2

#guard [(MPW_048_R, 3), (MPW_050_B, 1)].all fun (card, bonus) =>
  drive card bonus false == some true && drive card bonus true == some true

private def waltz : Option Bool := do
  let blade := weapon true
  let (s, source) ← placeCard (board [MPW_064_Y, blade]) payer .weapon blade
  let (s, response) ← placeInHand s payer MPW_064_Y
  let (s, topCard) ← placeCard s payer .deck ordinary
  let (s, putBack) ← placeInHand s payer reaction
  let setup ← runActions s (play response :: passBoth)
  let attacked ← runActions setup (swing source :: passBoth)
  let choosing ← resolveTrigger attacked
  let done ← runActions choosing [⟨.player payer, .handToDeckPick putBack⟩]
  let link ← done.combat.bind CombatChain.activeLink?
  return linkAttackPower done link == 6 &&
    (done.zone (.player payer .hand)).any (fun id => (done.cardDefOf? id).any (·.id == ordinary.id)) &&
    !(done.zone (.player payer .deck)).contains topCard &&
    ((done.zone (.player payer .deck)).head?.bind done.cardDefOf?).any (·.id == reaction.id)

#guard waltz == some true

end FabTest.TargetedAttackSupportSimulations
