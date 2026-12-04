module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarAttackAbilities

open Fab FabCards FabTest.CruSimulationFixtures

private def slicer := IAR.IAR_246_B

private def hero : CardDef := {
  id := ⟨"Wind Slicer hero fixture"⟩
  front := {
    name := "Fixture Hero", types := [.hero], life := some 20, keywords := [.arcaneBarrier 1]
    abilities := [.activated .instant false {} [] none false { body := .prim (.gainResource .controller (.const 1)) }] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario : Option Bool := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[slicer, hero]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 1, actionPoints := 1 }
  let (s, ownHero) ← placeCard s payer .hero hero
  let (s, target) ← placeCard s opponent .hero hero
  let (s, card) ← placeInHand s payer slicer
  let placed ← runActions s (act (.playCard card) :: passBoth)
  let source ← (placed.zone (.player payer .permanent)).head?
  let attacking ← runActions placed (act (.activateAbility source 0) :: passBoth ++ passBoth)
  let pending ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let hit ← resolveSingleTrigger pending
  let scheduled := hit.activeEffects.any fun effect =>
    effect.target == .player opponent && effect.op == .loseAllAbilities && effect.duration == .nextActionPhase
  let granted : ContinuousEffect := {
    id := hit.nextTimestamp, source := target, controller := opponent, target := .obj target
    op := .grantKeyword (.spellvoid 1), duration := .permanent, timestamp := ⟨hit.nextTimestamp⟩ }
  let closed := (closeCombatChainStep { hit with activeEffects := granted :: hit.activeEffects }).1
  let next := { closed with
    active := some opponent, phase := .actionPhase,
    activeEffects := (closed.startActionPhaseEffects opponent).activeEffects }
  let expired := next.expireEffects .thisActionPhase
  return slicer.wfBool && hit.lifeOf opponent == 19 && scheduled &&
    (hit.objectFace? target).any (fun face => face.abilities.length == 1) &&
    (next.objectFace? target).any (·.abilities.isEmpty) &&
    (next.characteristics target).any (fun chars =>
      chars.keywords.contains (.spellvoid 1) && !chars.keywords.contains (.arcaneBarrier 1)) &&
    (next.objectFace? ownHero).any (fun face => face.abilities.length == 1) &&
    (expired.objectFace? target).any (fun face => face.abilities.length == 1)

#guard scenario == some true

private def astralAmbience : Option Bool := do
  let astral := IAR.IAR_250_Y
  let shield := MON.MON_104
  let block : CardDef := {
    id := ⟨"Astral Ambience block fixture"⟩
    front := { name := "Fixture Block", types := [.block], defense := some 2 } }
  let s : GameState := {
    config := .ccDuel, cards := ⟨[astral, shield, block]⟩, active := some payer
    turn := 4, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 20).setLife opponent 20).setPool payer { resources := 2, actionPoints := 1 }
  let (s, source) ← placeInHand s payer astral
  let (s, defense) ← placeInHand s opponent block
  let attacking ← runActions s (act (.playCard source) :: passBoth ++ passBoth)
  let pending ← runActions attacking [⟨.player opponent, .defendCard defense⟩, ⟨.player opponent, .defendDone⟩]
  let fragmented ← resolveSingleTrigger pending
  let rewarded ← resolveSingleTrigger fragmented
  let link ← rewarded.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  let [token] := rewarded.zone (.player payer .permanent) | none
  let activate := act (.activateAbility attack 1 (some token))
  let granted ← runActions rewarded (activate :: passBoth)
  let updated ← granted.combat.bind CombatChain.activeLink?
  return astral.wfBool && (rewarded.cardDefOf? token).any (·.id == shield.id) &&
    !linkHasKeyword rewarded link .goAgain && (granted.obj? token).any (·.tapped) &&
    !(legalActions granted).contains activate && linkHasKeyword granted updated .goAgain

#guard astralAmbience == some true

end FabTest.IarAttackAbilities
