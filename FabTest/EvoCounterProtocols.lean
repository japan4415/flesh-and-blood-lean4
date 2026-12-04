module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoCounterProtocols

open Fab FabCards FabTest.CruSimulationFixtures

private def demolition := EVO.EVO_057_R
private def pulsewave := EVO.EVO_058_Y

private def shell : CardDef := {
  id := ⟨"Protocol Evo fixture"⟩
  front := { name := "Fixture Evo", types := [.equipment], subtypes := [.evo] } }

private def armor : CardDef := {
  id := ⟨"Protocol enemy equipment fixture"⟩
  front := { name := "Fixture Armor", types := [.equipment], subtypes := [.arms], defense := some 1 } }

private def item : CardDef := {
  id := ⟨"Protocol enemy item fixture"⟩
  front := { name := "Fixture Item", types := [.action], subtypes := [.item] } }

private def aura : CardDef := {
  id := ⟨"Protocol ineligible aura fixture"⟩
  front := { name := "Fixture Aura", types := [.action], subtypes := [.aura] } }

private def blocker (defense : Int) : CardDef := {
  id := ⟨"Protocol hand block " ++ toString defense⟩
  front := { name := "Fixture Action", types := [.action], defense := some defense } }

private def board : Option GameState := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[demolition, pulsewave, shell, armor, item, aura, blocker 1, blocker 2, blocker 3]⟩
    active := some payer, turn := 4, phase := .actionPhase, pending := [.priority payer 0]
    turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 1 }
  let (s, _) ← placeCard s payer .head shell
  let (s, _) ← placeCard s payer .chest shell
  some s

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def choose (id : ObjId) : Action := act (.pickShuffleCard (some id))
private def confirm : Action := act (.pickShuffleCard none)

private def payAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, held) ← placeInHand s payer card
  let attacking ← runActions s (act (.playCard held) :: passBoth)
  resolveSingleTrigger attacking

private def clear (selected : Bool) : Option Bool := do
  let s ← board
  let (s, first) ← placeCard s opponent .arms armor
  let (s, second) ← placeCard s opponent .permanent item
  let (s, ineligible) ← placeCard s opponent .permanent aura
  let s := [first, second, ineligible].foldl (fun state id => updateSingleObject state id (·.addCounterVal .steam 3)) s
  let ready ← payAttack s demolition
  let done ← runActions ready ((if selected then [choose first, choose second] else []) ++ [confirm])
  let steam (id : ObjId) := (done.obj? id).map (·.counterCount .steam)
  return demolition.wfBool && (legalActions ready).contains (choose first) &&
    (legalActions ready).contains (choose second) && !(legalActions ready).contains (choose ineligible) &&
    [first, second].all (fun id => steam id == some (if selected then 0 else 3)) && steam ineligible == some 3

private def reveal : Option Bool := do
  let s ← board
  let (s, low) ← placeInHand s opponent (blocker 1)
  let (s, exact) ← placeInHand s opponent (blocker 2)
  let (s, other) ← placeInHand s opponent (blocker 3)
  let ready ← payAttack s pulsewave
  let selecting ← runActions ready [defend (.pickShuffleCard (some low)), defend (.pickShuffleCard (some exact)),
    defend (.pickShuffleCard none)]
  let settled ← runActions selecting [choose low, confirm]
  let link ← settled.combat.bind CombatChain.activeLink?
  let [chosen] := link.defending | none
  let options := legalActions selecting
  return pulsewave.wfBool && (options.contains (choose low)) && !(options.contains (choose exact)) &&
    !(options.contains (choose other)) && (settled.cardDefOf? chosen).any (·.id == (blocker 1).id) &&
    settled.locate exact == some (.player opponent .hand)

#guard clear true == some true
#guard clear false == some true
#guard reveal == some true

end FabTest.EvoCounterProtocols
