module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.Provoke

open Fab FabCards FabTest.CruSimulationFixtures

private def provoke := HNT.HNT_117_B

private def blade (dominate : Bool) : CardDef := {
  id := ⟨if dominate then "Provoke dominating sword" else "Provoke sword"⟩
  front := {
    name := "Fixture Sword", types := [.weapon], subtypes := [.sword, .oneHanded], power := some 3
    keywords := if dominate then [.dominate] else []
    abilities := [WTR.weaponAttackAbility 1] } }

private def strike : CardDef := {
  id := ⟨"Provoke action attack"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3
    cost := some { actionPoints := 1 } } }

private def block : CardDef := {
  id := ⟨"Provoke action defender"⟩, front := { name := "Fixture Action", types := [.action], defense := some 2 } }

private def instant : CardDef := {
  id := ⟨"Provoke instant to discard"⟩, front := { name := "Fixture Instant", types := [.instant] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def victim (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (weapon action blocked : Bool) : Option Bool := do
  let sword := blade blocked
  let s : GameState := {
    config := .ccDuel, cards := ⟨[provoke, sword, strike, block, instant]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }
  let (s, source) ← if weapon then placeCard s payer .weapon sword else placeInHand s payer strike
  let (s, reaction) ← placeInHand s payer provoke
  let revealed := if action then block else instant
  let (s, target) ← placeInHand s opponent revealed
  let (s, existing) ← placeInHand s opponent block
  let attack := act (if weapon then .attackWeapon source else .playCard source)
  let waiting ← runActions s (attack :: passBoth ++ passBoth)
  let declared ← if blocked then runActions waiting [victim (.defendCard existing)] else some waiting
  let reactions ← runActions declared (victim .defendDone :: passBoth)
  let choosing ← runActions reactions (act (.playCard reaction) :: passBoth)
  if !weapon then
    return choosing.locate target == some (.player opponent .hand) &&
      !(legalActions choosing).contains (victim (.pickShuffleCard (some target)))
  else
    let picked ← runActions choosing [victim (.pickShuffleCard (some target))]
    let (finished, events) ← (step 64 picked (victim (.pickShuffleCard none))).toOption
    let link ← finished.combat.bind CombatChain.activeLink?
    let equipped := link.defending.filter fun id => (finished.cardDefOf? id).any (·.id == block.id)
    let zone := Zone.player opponent .graveyard
    return provoke.wfBool && events.contains (.revealed opponent target revealed.id) &&
      !(legalActions finished).contains (victim (.pickShuffleCard none)) &&
      if blocked then finished.locate target == some (.player opponent .hand) && equipped.length == 1
      else if action then finished.locate target == none && equipped.length == 1
      else equipped.isEmpty && (finished.zone zone).any
        (fun id => (finished.cardDefOf? id).any (·.id == instant.id))

#guard scenario true true false == some true
#guard scenario true true true == some true
#guard scenario true false false == some true
#guard scenario false true false == some true

end FabTest.Provoke
