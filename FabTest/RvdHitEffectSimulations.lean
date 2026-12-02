module

import FabCards.RVD
import FabTest.CruSimulationFixtures
meta import FabCards.RVD
meta import FabTest.CruSimulationFixtures

namespace FabTest.RvdHitEffectSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 40).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def weapon (id name : String) (kind : Subtype) : CardDef :=
  { id := ⟨id⟩
    front := { name, types := [.weapon], subtypes := [kind], power := some 3
               abilities := [.activated .action false { actionPoints := 1, resources := 1 } []
                 none false { body := .prim .weaponAttack }] } }

private def strike (id : String) (power : Int) (tags : List Subtype := []) : CardDef :=
  { id := ⟨id⟩
    front := { name := id, types := [.action], subtypes := .attack :: tags, power := some power
               defense := some 6, cost := some { actionPoints := 1 } } }

private def enterAttack (s : GameState) (action : ActionKind) : Option GameState :=
  runActions s (⟨.player payer, action⟩ :: (passBoth ++ passBoth))

private def react (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: passBoth)

private def twoReactions (swordCard eligible : Bool) : Option Bool := do
  let thrust := FabCards.RVD.DVR_014_R
  let blade := FabCards.RVD.DVR_023_B
  let tags := if eligible then [.sword] else [.club]
  let attack := strike "Test attack card for sword reactions" 3 tags
  let item := weapon "test-sword-reaction-weapon" "Test weapon" (if eligible then .sword else .club)
  let (armed, itemId) ← placeCard (board [thrust, blade, attack, item]) payer .weapon item
  let (holding, attackId) ← placeInHand armed payer attack
  let (readyThrust, thrustId) ← placeInHand holding payer thrust
  let (ready, bladeId) ← placeInHand readyThrust payer blade
  let action := if swordCard then ActionKind.playCard attackId else .attackWeapon itemId
  let reacting ← enterAttack ready action >>= react
  let first : Action := ⟨.player payer, .playCard thrustId⟩
  let second : Action := ⟨.player payer, .playCard bladeId⟩
  if !eligible then return !(legalActions reacting).contains first && !(legalActions reacting).contains second
  let buffed ← runActions reacting (first :: passBoth ++ second :: passBoth)
  let link ← buffed.combat.bind CombatChain.activeLink?
  return linkAttackPower buffed link == 6 && linkHasKeyword buffed link .goAgain

#guard [true, false].all fun card => [true, false].all fun sword => twoReactions card sword == some true

private def glistening (name : String) (eligible : Bool) : Option Bool := do
  let art := FabCards.RVD.DVR_008_Y
  let sword := weapon "test-glistening-sword" name .sword
  let other := weapon "test-glistening-other-dawnblade" "Dawnblade, Resplendent" .sword
  let (armed, source) ← placeCard (board [art, sword, other]) payer .weapon sword
  let (prepared, untouched) ← placeCard armed payer .weapon other
  let (ready, card) ← placeInHand prepared payer art
  let granted ← runActions ready (⟨.player payer, .playCard card⟩ :: passBoth)
  let begin := fun state => enterAttack state (.attackWeapon source)
  let deal := fun state => react state >>= (runActions · passBoth)
  let apply := fun state => if eligible then resolveSingleTrigger state else some state
  let first ← begin granted
  let firstLink ← first.combat.bind CombatChain.activeLink?
  let firstHit ← deal first
  let paid ← apply firstHit
  let next ← runActions paid (passBoth ++ passBoth)
  let second ← begin next
  let secondLink ← second.combat.bind CombatChain.activeLink?
  let secondHit ← deal second
  let settled ← apply secondHit
  let count (s : GameState) (id : ObjId) := (s.obj? id).map (·.counterCount .plusOnePower)
  return linkHasKeyword first firstLink .goAgain == eligible && !linkHasKeyword second secondLink .goAgain &&
    firstHit.pendingTriggers.length == (if eligible then 1 else 0) &&
    secondHit.pendingTriggers.length == (if eligible then 1 else 0) &&
    linkAttackPower second secondLink == (if eligible then 4 else 3) &&
    count settled source == some (if eligible then 2 else 0) && count settled untouched == some 0

#guard glistening "Dawnblade" true == some true
#guard glistening "Dawnblade, Resplendent" true == some true
#guard glistening "Other sword" false == some true

private def wreckingBall (strongDiscard : Bool) : Option Bool := do
  let ball := FabCards.RVD.RVD_013_R
  let strong := strike "Test Wrecking Ball high power draw" 6
  let weak := strike "Test Wrecking Ball low power discard" 5
  let hero := FabCards.WTR.WTR_001
  let start := board [ball, strong, weak, hero]
  let (host, _) ← placeCard start payer .hero hero
  let (rival, _) ← placeCard host opponent .hero hero
  let (arming, source) ← placeInHand rival payer ball
  let (holding, _) ← placeInHand arming payer weak
  let (victim, _) ← placeInHand holding opponent weak
  let (full, _) ← placeInHand victim opponent weak
  let (ready, _) ← placeCard full payer .deck strong
  let staged ← runActions ready (⟨.player payer, .playCard source⟩ :: passBoth)
  let [trigger] := staged.pendingTriggers | none
  let choosing ← runActions staged [⟨.player payer, .pickTriggerStart payer⟩]
  let target : Action := ⟨.player payer, .pickTrigger trigger.id (some opponent)⟩
  let drawn ← runActions choosing (target :: passBoth)
  let ownHand := Zone.player payer .hand
  let enemyHand := Zone.player opponent .hand
  let shuffled := (drawn.zone ownHand).filter (fun id => (drawn.cardDefOf? id).any (·.id == strong.id)) ++
    (drawn.zone ownHand).filter (fun id => (drawn.cardDefOf? id).any (·.id == weak.id))
  let discarded ← runActions drawn [⟨.chance, .shuffleOrder (if strongDiscard then shuffled else shuffled.reverse)⟩]
  let finished ← if strongDiscard then
      runActions discarded [⟨.chance, .shuffleOrder (discarded.zone enemyHand).reverse⟩]
    else some discarded
  let grave := finished.zone (.player payer .graveyard)
  return (legalActions choosing).contains target && shuffled.length == 2 &&
    grave.filterMap (fun id => (finished.cardDefOf? id).map (·.id)) == [if strongDiscard then strong.id else weak.id] &&
    (finished.zone enemyHand).length == (if strongDiscard then 1 else 2) &&
    finished.delayedTriggers.length == (if strongDiscard then 1 else 0)

#guard [true, false].all fun discard => wreckingBall discard == some true

end FabTest.RvdHitEffectSimulations
