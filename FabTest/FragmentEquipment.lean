module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.FragmentEquipment

open Fab FabCards FabTest.CruSimulationFixtures

private def gloves := OMN.OMN_039
private def veil := OMN.OMN_248

private def strike : CardDef := {
  id := ⟨"Fragment equipment attack fixture"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 4
    keywords := [.fragment], cost := some { actionPoints := 1 } } }

private def shield : CardDef := {
  id := ⟨"Fragment equipment blocker fixture"⟩
  front := { name := "Fixture Block", types := [.block], defense := some 2 } }

private def aura : CardDef := {
  id := ⟨"Fragment equipment aura fixture"⟩
  front := { name := "Fixture Aura", types := [.instant], subtypes := [.aura], cost := some {} } }

private def instant : CardDef := {
  id := ⟨"Fragment equipment instant fixture"⟩
  front := { name := "Fixture Instant", types := [.instant], cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[gloves, veil, strike, shield, aura, instant]⟩, active := some payer
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def beforeFragment (s : GameState) : Option (GameState × ObjId × ObjId) := do
  let (s, hit) ← placeInHand s payer strike
  let (s, block) ← placeInHand s opponent shield
  let ready ← runActions s (act (.playCard hit) :: passBoth ++ passBoth)
  let link ← ready.combat.bind CombatChain.activeLink?
  let attack ← link.attack
  return (ready, attack, block)

private def resolveFragment (s : GameState) (block : ObjId) : Option GameState := do
  let staged ← runActions s [⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩]
  resolveSingleTrigger staged

private def fingers : Option Bool := do
  let (s, arms) ← placeCard board payer .arms gloves
  let (before, attack, block) ← beforeFragment s
  let declared ← runActions before [⟨.player opponent, .defendDone⟩]
  let fractured ← resolveFragment before block
  let activation := act (.activateAbility arms 0 (some attack))
  let unbuffed ← fractured.combat.bind CombatChain.activeLink?
  let buffed ← runActions fractured (activation :: passBoth)
  let link ← buffed.combat.bind CombatChain.activeLink?
  return gloves.wfBool && !(legalActions declared).contains activation &&
    (legalActions fractured).contains activation && fractured.attacksFragmentedThisTurn == [attack] &&
    (buffed.poolOf payer).resources == 0 && (buffed.locate arms).isNone &&
    linkAttackPower fractured unbuffed + 2 == linkAttackPower buffed link &&
    link.powerBonus == 0

private def starfield : Option Bool := do
  let (s, head) ← placeCard board payer .head veil
  let (s, filler) ← placeInHand s payer instant
  let (s, first) ← placeInHand s payer aura
  let (s, second) ← placeInHand s payer aura
  let (before, attack, block) ← beforeFragment s
  let fractured ← resolveFragment before block
  let closed := (closeCombatChainStep fractured).1
  let closed := { closed with pending := [.priority payer 0] }
  let activation := act (.activateAbility head 0)
  let done ← runActions closed ([activation] ++ passBoth ++
    [act (.playCard filler)] ++ passBoth ++ [act (.playCard first)] ++ passBoth)
  let auraId ← (done.zone (.player payer .permanent)).head?
  let both ← runActions done (act (.playCard second) :: passBoth)
  let counters := (both.zone (.player payer .permanent)).map
    (fun id => (both.obj? id).map (·.counterCount OMN.holoCounter) |>.getD 0)
  return veil.wfBool && !(legalActions s).contains activation && (legalActions closed).contains activation &&
    closed.attacksFragmentedThisTurn == [attack] && (both.locate head).isNone &&
    (done.obj? auraId).any (fun object => object.counterCount OMN.holoCounter == 1) &&
    counters.length == 2 && counters.count 1 == 1 && counters.count 0 == 1

#guard fingers == some true
#guard starfield == some true

end FabTest.FragmentEquipment
