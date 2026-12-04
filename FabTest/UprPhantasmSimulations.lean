module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprPhantasmSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def attacker : CardDef := {
  id := ⟨"Illusionist fixture attack"⟩
  front := {
    name := "Fixture Illusionist Attack", types := [.action], subtypes := [.attack]
    supertypes := [.class_ .illusionist], power := some 7, keywords := [.phantasm, .goAgain],
    cost := some { actionPoints := 1 } } }

private def block : CardDef := {
  id := ⟨"Illusionist fixture blocker"⟩
  front := {
    name := "Fixture Blocker", types := [.action], subtypes := [.attack]
    power := some 6, defense := some 3 } }

private def board : GameState :=
  let game : GameState := {
    config := .ccDuel, cards := ⟨[UPR.UPR_151, UPR.UPR_154_B, attacker, block]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((game.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩
private def haunt (s : GameState) (ghost : ObjId) : Nat :=
  ((s.obj? ghost).map (·.counterCount (.named "haunt"))).getD 0

private def blockedPhantasm (s : GameState) : Option (GameState × ObjId) := do
  let (s, action) ← placeInHand s payer attacker
  let (s, blocker) ← placeInHand s opponent block
  let fighting ← runActions s (act (.playCard action) :: passBoth ++ passBoth)
  let responded ← runActions fighting [defend (.defendCard blocker), defend .defendDone]
  let attack ← responded.combat.bind CombatChain.activeLink? |>.bind (·.attack)
  return (responded, attack)

private def semblance : Option Bool := do
  let (prepared, spell) ← placeInHand board payer UPR.UPR_154_B
  let (prepared, ghost) ← placeCard prepared payer .arms UPR.UPR_151
  let (triggered, attack) ← blockedPhantasm prepared
  let [phantasm] := triggered.zone .stack | none
  let choosing ← runActions triggered [act (.playCard spell)]
  let cast ← runActions choosing [act (.pickObjectTarget attack)]
  let negated ← runActions cast passBoth
  let reaction ← runActions negated passBoth
  let link ← reaction.combat.bind CombatChain.activeLink?
  let reinforced := { reaction with
    combat := reaction.combat.map fun chain =>
      chain.updateActiveLink fun active => { active with grantedKeywords := .phantasm :: active.grantedKeywords } }
  let damage ← runActions reaction passBoth
  let check := publicCardTargetChoices triggered opponent
    { kind := .controlledAttackOnChainOrQueue, filter := { supertypes := [.class_ .illusionist] } }
  return UPR.UPR_154_B.wfBool && check == some [] && negated.locate phantasm == none &&
    negated.zone .stack == [] && reaction.locate attack == some .combatChain &&
    !linkHasKeyword reinforced (reinforced.combat.bind CombatChain.activeLink? |>.getD link) .phantasm &&
    damage.lifeOf opponent == 26 && haunt damage ghost == 0

private def ghostlyTouch : Option Bool := do
  let (prepared, ghost) ← placeCard board payer .arms UPR.UPR_151
  let (triggered, _) ← blockedPhantasm prepared
  let destroyed ← runActions triggered passBoth
  let [trigger] := destroyed.pendingTriggers | none
  let stacked ← runActions destroyed [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let haunted ← if (stacked.zone .stack).isEmpty then some stacked else runActions stacked passBoth
  let ready := updateSingleObject (haunted.setPool payer { actionPoints := 1, resources := 3 })
    ghost (·.addCounterVal (.named "haunt") 3)
  let announced ← runActions ready [act (.activateAbility ghost 1)]
  let animated ← runActions announced passBoth
  let chars ← animated.characteristics ghost
  let attackLayer ← runActions animated [act (.activateAbility ghost 0)]
  let combat ← runActions attackLayer passBoth
  let link ← combat.combat.bind CombatChain.activeLink?
  let defending ← runActions combat passBoth
  let resolved ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let closed ← runActions resolved (passBoth ++ passBoth)
  let restored := { closed with turn := closed.turn + 1 }
  return UPR.UPR_151.wfBool && haunt haunted ghost == 1 && haunt animated ghost == 3 &&
    chars.name == "" && chars.types.isEmpty && chars.subtypes == [.ally] &&
    chars.supertypes == [.class_ .illusionist] && chars.basePower == some 3 &&
    chars.life == some 3 && chars.keywords.contains .phantasm &&
    livingPermanent? animated ghost == some (payer, 3) &&
    (animated.poolOf payer).actionPoints == 1 && (attackLayer.poolOf payer).resources == 0 &&
    link.attackSource == some ghost && combat.locate ghost == some .combatChain &&
    closed.locate ghost == some (.player payer .arms) && closed.lifeOf opponent == 27 &&
    (restored.characteristics ghost).any (·.types.contains .equipment) && (livingPermanent? restored ghost).isNone

#guard semblance == some true
#guard ghostlyTouch == some true

end FabTest.UprPhantasmSimulations
