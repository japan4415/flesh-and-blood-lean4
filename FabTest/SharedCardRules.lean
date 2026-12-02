module

import FabCards.MPG
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SharedCardRules

open Fab FabCards FabTest.CruSimulationFixtures

private def depthsCards := [PEN.PEN_195_R, PEN.PEN_196_Y, PEN.PEN_197_B]
private def sanctuary := ROS.ROS_027
private def valda := MPG.MPG_001
private def shadows := PEN.PEN_194_Y
private def limbs := PEN.PEN_216
private def axe := HVY.HVY_007
private def sword := HVY.HVY_096

private def ordinary : CardDef :=
  { id := ⟨"fixture-shared-rules-attack"⟩
    front := {
      name := "Fixture attack action", types := [.action], subtypes := [.attack]
      power := some 6, cost := some { actionPoints := 1 } } }

private def earth : CardDef :=
  { id := ⟨"fixture-shared-rules-earth"⟩
    front := { name := "Fixture Earth", types := [.action], supertypes := [.talent .earth] } }

private def table : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨depthsCards ++ [sanctuary, valda, shadows, limbs, axe, sword, ordinary, earth,
      WTR.WTR_075]⟩
    turn := 9, active := some payer, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 9, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def hasCard (s : GameState) (owner : PlayerId) (zone : ZoneKind) (card : CardDef) : Bool :=
  (s.zone (.player owner zone)).any fun id => (s.cardDefOf? id).any (·.id == card.id)

#guard (depthsCards ++ [sanctuary, valda, shadows, limbs, axe, sword]).all fun card =>
  card.status == .full && card.front.wfBool

#guard sanctuary.front.abilities == UPR.UPR_183.front.abilities &&
  valda.front.abilities == EVR.EVR_019.front.abilities &&
  shadows.front.abilities == MON.MON_124_Y.front.abilities &&
  limbs.front.abilities == ROS.ROS_029.front.abilities

private def draws (n : Nat) : Option Bool := do
  let (s, _) ← placeCard table payer .hero valda
  let s ← ([0, 1] : List Nat).foldlM (fun current _ => do
    let (s, _) ← placeCard current opponent .deck ordinary
    some s) s
  let (drawn, events) := drawEffectCards s opponent n
  let queued := queueRuleEventTriggers drawn events
  let expected := min n 2
  return queued.pendingTriggers.map (·.effect) ==
    (if n == 0 then [] else [.prim (.createToken .controller WTR.WTR_075.id expected)])

#guard [0, 1, 2, 3].all fun n => draws n == some true

private def replacement (zone : ZoneKind) : Option Bool := do
  let (s, id) ← placeCard table payer zone shadows
  let (after, moved) ← moveRuleObj s id (.player payer .graveyard) .top false
  return after.locate moved == some (.player payer .banished)

#guard [ZoneKind.hand, .deck, .arsenal].all fun zone => replacement zone == some true

private def lignum : Option Bool := do
  let (s, gear) ← placeCard table payer .legs limbs
  let (s, id) ← placeCard s payer .banished earth
  let s ← ([0, 1, 2] : List Nat).foldlM (fun current _ => do
    let (s, _) ← placeCard current payer .banished earth
    some s) s
  let concealed := updateSingleObject s id (fun obj => { obj with faceDown := true })
  return objEffectiveDefense s gear == (objEffectiveDefense concealed gear).map (· + 1)

#guard lignum == some true

private def meataxe : Option Bool := do
  let (s, weapon) ← placeCard table payer .weapon axe
  let (s, held) ← placeInHand s payer ordinary
  let (s, _) ← placeCard s payer .deck earth
  let onAttack ← runActions s (act (.attackWeapon weapon) :: passBoth)
  let waiting ← resolveSingleTrigger onAttack
  let drawn ← (waiting.zone (.player payer .hand)).find? (· != held)
  let result ← runActions waiting [⟨.chance, .shuffleOrder [drawn, held]⟩]
  return (result.poolOf payer).resources == 7 && result.zone (.player payer .hand) == [held] &&
    hasCard result payer .graveyard earth && (result.zone (.player payer .deck)).isEmpty

#guard meataxe == some true

private def parry (weaponAttack : Bool) : Option Bool := do
  let (s, defender) ← placeCard table opponent .weapon sword
  let (s, attacker) ← if weaponAttack then placeCard s payer .weapon sword else placeInHand s payer ordinary
  let action := if weaponAttack then ActionKind.attackWeapon attacker else .playCard attacker
  let opened ← runActions s (act action :: passBoth ++ passBoth)
  let blocking ← runActions opened [other (.defendCard defender), other .defendDone]
  let link ← blocking.combat.bind CombatChain.activeLink?
  let defended ← link.defending.head?
  let closed ← runActions blocking (passBoth ++ passBoth ++ passBoth ++ passBoth)
  return cardDefenseOnLink blocking link defended == (if weaponAttack then 2 else 0) &&
    closed.combat.isNone && hasCard closed opponent .graveyard sword &&
    (!weaponAttack || hasCard closed payer .weapon sword)

#guard [false, true].all fun weaponAttack => parry weaponAttack == some true

private def depths (depth : CardDef) : Option Bool := do
  let (s, attacker) ← placeInHand table payer ordinary
  let (s, card) ← placeInHand s opponent depth
  let started ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  let announced ← runActions started [other (.defendCard card), other .defendDone]
  let delayed ← resolveSingleTrigger announced
  let (closing, _) ← (List.replicate 4 passBoth).foldlM (fun (s, ready) pair => do
    if ready then some (s, ready) else do
      let after ← runActions s pair
      return (after, !after.pendingTriggers.isEmpty)) (delayed, false)
  let [trigger] := closing.pendingTriggers | none
  let closed ← runActions closing [act (.pickTriggerStart opponent), other (.pickTrigger trigger.id)]
  return delayed.delayedTriggers.any (·.watch == .combatClose) &&
    hasCard closed opponent .banished depth && !hasCard closed opponent .graveyard depth

#guard depthsCards.all fun card => depths card == some true

end FabTest.SharedCardRules
