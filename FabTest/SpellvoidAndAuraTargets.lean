module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SpellvoidAndAuraTargets

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Spellvoid test attack"⟩
    front := { name := "Spellvoid test attack", types := [.action], subtypes := [.attack],
               power := some 3, defense := some 2, cost := some { actionPoints := 1 } } }

private def ordinaryAura : CardDef :=
  { id := ⟨"Gloves test nontoken aura"⟩
    front := { name := "Gloves test nontoken aura", types := [.action], subtypes := [.aura] } }

private def removal : CardDef :=
  { id := ⟨"Gloves test removal"⟩
    front := { name := "Gloves test removal", types := [.instant], playEffect := some {
      body := .destroyPermanentChoice .controller { subtypes := [.arms] } false .nop .nop } } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨attack :: removal :: ordinaryAura :: cards⟩, active := some payer
    turn := 5, turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 8 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def hasSpellvoid (s : GameState) (id : ObjId) (amount : Nat) : Bool :=
  (spellvoidEffects s payer).any fun effect => effect.source == id && effect.action == .spellvoidPrevent amount

private def mask : Option Bool := do
  let card := PEN.PEN_030
  let (s, maskId) ← placeCard (board [card]) payer .head card
  let (s, first) ← placeInHand s payer attack
  let (s, second) ← placeInHand s payer attack
  let firstLink ← runActions s (act (.playCard first) :: passBoth ++ passBoth)
  let betweenLinks ← runActions firstLink (defend .defendDone :: passBoth ++ passBoth ++ passBoth)
  let secondLink ← runActions betweenLinks (act (.playCard second) :: passBoth ++ passBoth)
  let replaced := secondLink.combat.map fun chain =>
    chain.updateActiveLink fun link => { link with attacker := opponent }
  let otherOwner := { secondLink with combat := replaced }
  let (closed, _) ← (advance 64 { secondLink with combat := none, pending := [.priority payer 0] } []).toOption
  return card.wfBool && !(hasSpellvoid s maskId 1) && (arcaneBarrierEffects s payer).length == 1 &&
    hasSpellvoid firstLink maskId 1 && hasSpellvoid secondLink maskId 2 && hasSpellvoid otherOwner maskId 1 &&
    !(hasSpellvoid closed maskId 1) && !(hasSpellvoid closed maskId 2)

#guard mask == some true

private def boo : Option Bool := do
  let card := PEN.PEN_156_Y
  let (s, ally) ← placeCard (board [card]) payer .permanent card
  let paid ← runActions s [act (.activateAbility ally 0)]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let damagingFrame := Frame.run opponent ⟨0⟩ false [] [.prim (.dealDamage .arcane (.seated payer) (.const 2))]
  let (damaging, _) ← (advance 64 { s with pending := damagingFrame :: s.pending } []).toOption
  let [prevention] := spellvoidEffects s payer | none
  let result ← runActions damaging [act (.pickReplacement (some prevention.id))]
  return card.wfBool && card.front.keywords.contains .wateryGrave && hasSpellvoid s ally 2 &&
    (paid.obj? ally).any (·.tapped) && !hasSpellvoid paid ally 2 && !hasSpellvoid attacking ally 2 &&
    (paid.poolOf payer).resources == 8 && (paid.poolOf payer).actionPoints == 2 &&
    link.attackSource == some ally && linkAttackPower attacking link == 2 &&
    result.lifeOf payer == 40 && (result.locate ally).isNone

#guard boo == some true

private def gloves (chooseOwn removeTarget : Bool) : Option Bool := do
  let card := PEN.PEN_109
  let token := SUP.SUP_241
  let (s, gear) ← placeCard (board [card, token]) payer .arms card
  let (s, ordinary) ← placeCard s opponent .permanent ordinaryAura
  let (s, cast) ← placeInHand s payer removal
  let noTokens ← runActions s (act (.playCard cast) :: passBoth)
  let tokens := createTokens (createTokens s payer token.id 1) opponent token.id 1
  let [ours] := tokens.zone (.player payer .permanent) | none
  let theirs ← (tokens.zone (.player opponent .permanent)).find? (· != ordinary)
  let waiting ← runActions tokens (act (.playCard cast) :: passBoth)
  let [trigger] := waiting.pendingTriggers | none
  let choosing ← runActions waiting [act (.pickTriggerStart payer)]
  let target (id : ObjId) := act (.pickTrigger trigger.id none (some id))
  let selected := if chooseOwn then ours else theirs
  let remaining := if chooseOwn then theirs else ours
  let (stacked, events) ← (step 64 choosing (target selected)).toOption
  let [layer] := stacked.zone .stack | none
  let resolving := if removeTarget then (destroyObject stacked selected).1 else stacked
  let settled ← runActions resolving passBoth
  return card.wfBool && noTokens.pendingTriggers.isEmpty && (noTokens.locate gear).isNone &&
    (legalActions choosing).contains (target ours) && (legalActions choosing).contains (target theirs) &&
    !(legalActions choosing).contains (target ordinary) && events.contains (.targetedAura layer selected) &&
    (settled.locate selected).isNone && (settled.locate remaining).isSome && (settled.locate ordinary).isSome

#guard [false, true].all fun chooseOwn => [false, true].all fun removeTarget => gloves chooseOwn removeTarget == some true

end FabTest.SpellvoidAndAuraTargets
