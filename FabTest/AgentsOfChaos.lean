module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.AgentsOfChaos

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef := {
  id := ⟨"Agent Stealth"⟩, front := {
    name := "Fixture Stealth", supertypes := [.class_ .assassin], types := [.action], subtypes := [.attack],
    power := some 2, keywords := [.stealth], cost := some { actionPoints := 1 } } }
private def otherHero : CardDef := {
  id := ⟨"Agent Original Hero"⟩, front := {
    name := "Fixture Original Hero", types := [.hero], life := some 35, intellect := some 4 } }
private def agents := [HNT.HNT_003, HNT.HNT_004, HNT.HNT_005, HNT.HNT_006, HNT.HNT_007, HNT.HNT_008]
private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[HNT.HNT_001, HNT.HNT_002, HNT.HNT_011, attack, otherHero, HNT.Meta.HNT_016_B_meta] ++ agents⟩
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0], markedPlayers := [payer, opponent] }
  ((s.setLife payer 24).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (a : ActionKind) : Action := ⟨.player payer, a⟩
private def effect (s : GameState) (source : ObjId) (body : Effect) : Option (GameState × List Event) :=
  (advance 64 { s with pending := [.run payer source false [] [body], .flushTriggers, .priority payer 0] } []).toOption
private def become (s : GameState) (hero : ObjId) (card : CardDef) : Option (GameState × List Event) :=
  effect s hero (.prim (.transform (.becomeDemiHero card.id)))

private def preserved : Option Bool := do
  let (s, hero) ← placeCard board payer .hero otherHero
  let bonus : ContinuousEffect := {
    id := s.nextTimestamp, source := ⟨999⟩, controller := payer, target := .obj hero
    op := .addIntellect 1, timestamp := ⟨s.nextTimestamp⟩ }
  let prepared := { s with activeEffects := [bonus], nextTimestamp := s.nextTimestamp + 1 }
  let (redback, events) ← become prepared hero HNT.HNT_006
  let (_, repeated) ← become redback hero HNT.HNT_006
  let (returned, _) ← effect redback hero (.prim (.transform .returnToBaseHero))
  let expect := (returned.characteristics hero).any (fun chars =>
    chars.name == otherHero.front.name && chars.intellect == some 5 && chars.life == some 35)
  return events.contains (.becameDemiHero payer hero HNT.HNT_006.id) && repeated.isEmpty &&
    redback.heroTargetObject? payer == some hero && returned.heroTargetObject? payer == some hero &&
    (redback.characteristics hero).any (fun chars => chars.name == HNT.HNT_006.front.name &&
      chars.intellect == some 5 && chars.life == some 35) &&
    redback.lifeOf payer == 24 && returned.lifeOf payer == 24 &&
    isPlayerMarked returned payer && expect

private def markedAttack : Option Bool := do
  let (s, source) ← placeCard board payer .hero HNT.HNT_001
  let (s, card) ← placeInHand s payer attack
  let attacking ← runActions s (act (.playCard card) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let sourceObject ← attacking.obj? source
  let key : ContinuousPowerGainKey := (source, sourceObject.timestamp, 1)
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let triggered ← resolveSingleTrigger hit
  let finished ← triggered.combat.bind CombatChain.activeLink?
  return (linkContinuousPowerChanges attacking link).lookup key == some 1 &&
    (linkContinuousPowerChanges triggered finished).lookup key == none &&
    linkAttackPower attacking link == 3 && hit.lifeOf opponent == 27 &&
    !isPlayerMarked hit opponent && linkHasKeyword triggered finished .goAgain

private def trapPermission : Option Bool := do
  let (s, hero) ← placeCard board payer .hero HNT.HNT_001
  let (s, top) ← placeCard s payer .deck HNT.Meta.HNT_016_B_meta
  let (trapped, events) ← become s hero HNT.HNT_008
  let prepared ← resolveSingleTrigger trapped
  let chosen ← runActions prepared [act (.pickMay true)]
  let .chooseShuffleCards who 1 [eligible] [] false (some search) :: _ := chosen.pending | none
  let selected ← runActions chosen [act (.pickShuffleCard (some top))]
  let (shuffling, banishEvents) ← (step 64 selected (act (.pickShuffleCard none))).toOption
  let banished ← runActions shuffling [⟨.chance, .shuffleOrder (shuffling.zone (.player payer .deck))⟩]
  let [card] := banished.zone (.player payer .banished) | none
  let played ← runActions banished [act (.playCard card)]
  let expires := ({ banished with active := some payer }).startTurnEffects
  let survives := ({ banished with active := some opponent }).startTurnEffects
  return events.contains (.becameDemiHero payer hero HNT.HNT_008.id) && who == payer && eligible == top &&
    search.moveFaceDown && !search.reveal && !search.mayFail && search.shuffleAfter &&
    search.faceDownPlayableFilter == some { subtypes := [.trap] } &&
    (banished.obj? card).any (·.faceDown) && !(banishEvents.any fun
      | .revealed .. => true
      | _ => false) &&
    canPlayFromBanished survives payer card && !canPlayFromBanished expires payer card &&
    played.zone (.player payer .banished) == [] && played.zone .stack != []

#guard ([HNT.HNT_001, HNT.HNT_002, HNT.HNT_011] ++ agents).all CardDef.wfBool
#guard preserved == some true
#guard markedAttack == some true
#guard trapPermission == some true

end FabTest.AgentsOfChaos
