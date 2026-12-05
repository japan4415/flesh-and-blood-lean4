module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilPitchCounts

open Fab FabCards FabTest.CruSimulationFixtures

private def blue := WTR.WTR_205_B
private def red := WTR.WTR_203_R
private def deep := MST.MST_084_B
private def wide := MST.MST_085_B
private def sky := MST.MST_086_B
private def visits := MST.MST_033_R

private def barrier : CardDef :=
  { id := ⟨"fixture-mistveil-pitch-barrier"⟩
    front := {
      name := "Fixture pitch barrier", types := [.equipment], subtypes := [.chest]
      keywords := [.arcaneBarrier 3] } }

private def board (cards : List CardDef := []) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [blue, red, deep, wide, sky, visits, barrier]⟩,
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 10 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def pitchAway (s : GameState) (player : PlayerId) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s player card
  let (pitched, moved, _) ← pitchOne ready player id
  (moveObj pitched moved (.player player .banished)).map Prod.fst

private def powers : Option Bool := do
  let initial ← pitchAway (board []) opponent blue
  let initial ← pitchAway initial payer red
  let before ← pitchAway initial payer blue
  let (s, attack) ← placeInHand before payer deep
  let (s, reaction) ← placeInHand s payer wide
  let defending ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let first ← defending.combat.bind CombatChain.activeLink?
  let target ← first.attack
  let reacting ← runActions defending (other .defendDone :: passBoth)
  let boosted ← runActions reacting ([act (.playCard reaction), act (.pickObjectTarget target)] ++ passBoth)
  let later ← pitchAway boosted payer blue
  let after ← later.combat.bind CombatChain.activeLink?
  return deep.front.wfBool && wide.front.wfBool && (later.zone (.player payer .pitch)).isEmpty &&
    linkAttackPower defending first == 6 && linkAttackPower boosted after == 7 &&
    linkAttackPower later after == 8

#guard powers == some true

private def defense : Option Bool := do
  let prepared ← pitchAway ((board []).setPool opponent { resources := 10 }) opponent blue
  let (s, attack) ← placeInHand prepared payer deep
  let (s, reaction) ← placeInHand s opponent sky
  let defending ← runActions s (act (.playCard attack) :: passBoth ++ passBoth)
  let reacting ← runActions defending (other .defendDone :: passBoth)
  let guarded ← runActions reacting (act .pass :: other (.playCard reaction) :: passBoth.reverse)
  let link ← guarded.combat.bind CombatChain.activeLink?
  let later ← pitchAway guarded opponent blue
  let printed := (sky.front.defense.getD 0).toNat
  return sky.front.wfBool && linkTotalDefense guarded link == printed + 1 &&
    linkTotalDefense later link == printed + 2

#guard defense == some true

private def enters (card : CardDef) (beforeEntry : Bool) : Option Bool := do
  let s := board [card]
  let prepared ← if beforeEntry then pitchAway s payer blue else some s
  let (s, id) ← placeInHand prepared payer card
  let installed ← runActions s (act (.playCard id) :: passBoth)
  let [aura] := installed.zone (.player payer .permanent) | none
  let later ← pitchAway installed payer blue
  let count := if beforeEntry then 1 else 0
  return card.front.wfBool && (installed.obj? aura).any (fun obj => obj.counterCount .plusOnePower == count) &&
    (later.obj? aura).any (fun obj => obj.counterCount .plusOnePower == count)

#guard [MST.MST_043_R, MST.MST_044_Y, MST.MST_045_B].all fun card =>
  enters card true == some true && enters card false == some true

private def paysBarrierFirst : Option Bool := do
  let (s, aura) ← placeCard ((board []).setPool payer {}) payer .permanent visits
  let (s, equipment) ← placeCard s payer .chest barrier
  let (s, pitch) ← placeInHand s payer blue
  let frame ← damagePreventionFrame? s payer .arcane 7
  let .arcaneDamage _ effects _ _ _ := frame | none
  let quoted ← effects.find? (·.source == equipment)
  let (offered, _) ← (advance 64 { s with pending := frame :: s.pending } []).toOption
  let (spent, events) ← do
    let selected ← runActions offered [act (.pickReplacement (some quoted.id))]
    (step 64 selected (act (.pitchCard pitch))).toOption
  return visits.front.wfBool && (s.characteristics aura).any (·.keywords.contains (.ward 0)) &&
    spent.locate aura == none && spent.lifeOf payer == 29 &&
    events.contains (.damageDealt payer .arcane 1)

#guard paysBarrierFirst == some true

private def wardZero : Option Bool := do
  let (s, aura) ← placeCard (board []) payer .permanent visits
  let (spent, events) := applyDamageWithPrevention s payer .physical 2
  return spent.lifeOf payer == 28 && spent.locate aura == none && events.contains (.destroyed aura)

#guard wardZero == some true

end FabTest.MistveilPitchCounts
