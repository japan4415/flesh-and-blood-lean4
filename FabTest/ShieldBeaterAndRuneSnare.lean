module

import FabCards.MPG
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShieldBeaterAndRuneSnare

open Fab FabCards FabTest.CruSimulationFixtures

private def shield := PEN.PEN_015
private def snare := PEN.PEN_084_R
private def visit := MPG.MPG_021_B

private def token : CardDef := {
  id := ⟨"Rune Snare aura fixture"⟩
  front := { name := "Fixture Aura", types := [.token], subtypes := [.aura] } }

private def attack : CardDef := {
  id := ⟨"Rune Snare attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack],
    cost := some { actionPoints := 1 }, power := some 3 } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[shield, snare, visit, token, attack]⟩, active := some payer,
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def shieldScenario : Option Bool := do
  let (s, hammer) ← placeCard board payer .weapon shield
  let (s, ours) ← placeInHand s payer visit
  let (s, theirs) ← placeInHand s opponent visit
  let s := updateSingleObject (updateSingleObject s ours (fun o => { o with controller := opponent }))
    theirs (fun o => { o with controller := payer })
  let fought ← runActions s (act (.attackWeapon hammer) :: passBoth)
  let link ← fought.combat.bind CombatChain.activeLink?
  let exhausted := (fought.obj? hammer).any (·.tapped)
  return shield.wfBool && exhausted && (fought.poolOf payer).resources == 0 &&
    linkAttackPower fought link == 5 && (fought.characteristics ours).any (·.keywords.contains .goAgain) &&
    !(fought.characteristics theirs).any (·.keywords.contains .goAgain)

private def runeScenario (amount : Nat) : Option Bool := do
  let (s, card) ← placeInHand board payer attack
  let (s, trap) ← placeInHand s opponent snare
  let (withTokens, events, _) := execPrim s payer card [] (.createToken .controller token.id amount)
  let prepared := queueRuleEventTriggers withTokens events (before := some s)
  let (elsewhere, otherEvents, _) := execPrim prepared opponent trap [] (.createToken .controller token.id 2)
  let prepared := queueRuleEventTriggers elsewhere otherEvents (before := some prepared)
  let defending ← runActions prepared (act (.playCard card) :: passBoth ++ passBoth)
  let defended ← runActions defending [defend (.defendCard trap), defend .defendDone]
  if amount < 2 then return defended.pendingTriggers.isEmpty else
  let choosing ← resolveSingleTrigger defended
  let destroyed ← runActions choosing [defend (.pickMode 0)]
  return defended.pendingTriggers.length == 1 &&
    (destroyed.zone (.player payer .permanent)).length == amount - 1 &&
    (destroyed.zone (.player opponent .permanent)).length == 2

#guard snare.wfBool
#guard shieldScenario == some true
#guard runeScenario 1 == some true
#guard runeScenario 2 == some true

end FabTest.ShieldBeaterAndRuneSnare
