module

import FabCards.EVO
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.Singularity

open Fab FabCards FabTest.CruSimulationFixtures

private def singularity := EVO.EVO_010_R
private def startingHero := EVO.EVO_008
private def weapon := TCC.TCC_002

private def attack : CardDef := {
  id := ⟨"Singularity fixture attack"⟩,
  front :=
    { name := "Test Attack", types := [.action], subtypes := [.attack]
      supertypes := [.class_ .mechanologist], cost := some { actionPoints := 1 }
      power := some 4, defense := some 3 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def transform (full : Bool) : Option GameState := do
  let s : GameState := {
    config := .ccDuel,
    cards := ⟨[singularity, startingHero, weapon, attack, TCC.TCC_003,
      EVO.EVO_042_R, EVO.EVO_043_R, EVO.EVO_044_R, EVO.EVO_045_R]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 19).setLife opponent 30).setPool payer { actionPoints := 3, resources := 12 }
  let (s, _) ← placeCard s payer .hero startingHero
  let (s, _) ← placeCard s payer .weapon weapon
  let (s, head) ← placeCard s payer .head EVO.EVO_042_R
  let (s, _) ← placeCard s payer .chest EVO.EVO_043_R
  let (s, _) ← placeCard s payer .arms EVO.EVO_044_R
  let s ← if full then (placeCard s payer .legs EVO.EVO_045_R).map Prod.fst else some s
  let (s, subcard) ← placeCard s payer .subcards TCC.TCC_003
  let s := updateSingleObject s subcard (fun object => { object with subCardOf := some head })
  let (s, spell) ← placeInHand s payer singularity
  runActions s (act (.playCard spell) :: passBoth)

private def completion : Option Bool := do
  let failed ← transform false
  let finished ← transform true
  let hero ← finished.heroTargetObject? payer
  let defeated := checkHeroDefeat (destroyObject finished hero).1
  return singularity.wfBool && finished.lifeOf payer == 19 && finished.intellectOf payer == 3 &&
    (finished.objectFace? hero).any (fun face =>
      face.name == "Teklovossen, the Mechropotent" && face.life == some 19 &&
      face.hasType .hero && face.hasType .demiHero) &&
    (finished.zone (.player payer .soul)).length == 7 &&
    (finished.zone (.player payer .subcards)).isEmpty && (finished.equippedCardIds payer).isEmpty &&
    finished.countMatchingEquippedCards payer TCC.equippedEvo == 4 &&
    defeated.result == some (.won [opponent]) && (failed.zone (.player payer .soul)).isEmpty &&
    (failed.zone (.player payer .graveyard)).any (fun id => (failed.cardDefOf? id).any (·.id == singularity.id))

private def defense : Option Bool := do
  let s ← transform true
  let hero ← s.heroTargetObject? payer
  let s := { s.setPool opponent { actionPoints := 1 } with
    active := some opponent, pending := [.priority opponent 0] }
  let (s, card) ← placeInHand s opponent attack
  let defending ← runActions s (other (.playCard card) :: passBoth.reverse ++ passBoth.reverse)
  let blocked ← runActions defending [act (.defendCard hero)]
  let link ← blocked.combat.bind CombatChain.activeLink?
  let closed ← runActions blocked (act .defendDone :: (List.replicate 4 passBoth.reverse).flatten)
  return blocked.heroTargetObject? payer == some hero &&
    (blocked.zone .combatChain).contains hero && link.defending.contains hero &&
    linkTotalDefense blocked link == 6 && blocked.countMatchingEquippedCards payer TCC.equippedEvo == 4 &&
    (closed.zone (.player payer .hero)).contains hero && closed.heroTargetObject? payer == some hero &&
    (closed.obj? hero).any (·.minusDefenseCounters == 1) && closed.lifeOf payer == 19

private def activate : Option Bool := do
  let s ← transform true
  let hero ← s.heroTargetObject? payer
  let (s, discard) ← placeInHand s opponent attack
  let start ← (legalActions s).find? fun action => match action.kind with
    | .activateAbility object _ _ _ => object == hero
    | _ => false
  let soul := s.zone (.player payer .soul)
  let [first, second] := soul.take 2 | none
  let choosing ← runActions s [start]
  let paid ← runActions choosing [
    act (.pickShuffleCard (some first)), act (.pickShuffleCard (some second)), act (.pickShuffleCard none)]
  let attacking ← runActions paid passBoth
  let link ← attacking.combat.bind CombatChain.activeLink?
  let discarding ← resolveSingleTrigger attacking
  let pick := other (.pickDiscardCard discard)
  let discarded ← if (legalActions discarding).contains pick then runActions discarding [pick] else some discarding
  let closed ← runActions discarded
    (passBoth ++ [other .defendDone] ++ passBoth ++ passBoth ++ passBoth ++ passBoth)
  return (attacking.zone (.player payer .soul)).length == 5 &&
    (attacking.zone (.player payer .banished)).length == 2 &&
    (attacking.poolOf payer).resources == 3 && link.attackSource == some hero &&
    attacking.heroTargetObject? payer == some hero &&
    linkAttackPower attacking link == 6 && attacking.pendingTriggers.length == 1 &&
    (discarded.zone (.player opponent .hand)).isEmpty &&
    (discarded.zone (.player opponent .graveyard)).length == 1 &&
    (closed.zone (.player payer .hero)).contains hero && closed.lifeOf opponent == 24

private def goAgain : Option Bool := do
  let s ← transform true
  let (s, card) ← placeInHand s payer attack
  let attacking ← runActions s (act (.playCard card) :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacking link .goAgain

#guard completion == some true
#guard defense == some true
#guard activate == some true
#guard goAgain == some true

end FabTest.Singularity
