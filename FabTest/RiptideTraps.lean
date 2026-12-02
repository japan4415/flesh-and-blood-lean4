module

import FabCards.PEN
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.RiptideTraps

open Fab FabCards FabTest.CruSimulationFixtures

private def regular := WTR.WTR_203_R
private def goAgain := WTR.WTR_098_R
private def bow := DYN.DYN_151
private def arrow := DYN.DYN_165_R
private def aegis := DYN.DYN_246
private def reaction : CardDef :=
  { id := ⟨"fixture-trap-attacker-reaction"⟩
    front := { name := "Fixture attack reaction", types := [.attackReaction], cost := some {} } }

private def fixture (cards : List CardDef) (active : PlayerId := payer) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[regular, goAgain, reaction, bow, arrow, aegis] ++ cards⟩,
    active := some active, turnOrder := [payer, opponent], phase := .actionPhase, turn := 4,
    pending := [.priority active 0] }
  let assets : AssetPool := { resources := 14, actionPoints := 4 }
  (((s.setLife payer 30).setLife opponent 30).setPool payer assets).setPool opponent assets

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def load (s : GameState) (card : CardDef) : Option (GameState × ObjId) :=
  (placeCard s payer .arsenal card).map fun (after, id) =>
    (updateSingleObject after id (fun obj => { obj with faceDown := true }), id)

private def riptideLoads (hero : CardDef) (accept : Bool) : Option Bool := do
  let (s, heroId) ← placeCard (fixture [hero]) payer .hero hero
  let (s, spare) ← placeInHand s payer goAgain
  let (fromArsenal, arsenalId) ← load s regular
  let noTrigger ← runActions fromArsenal [act (.playCard arsenalId)]
  let (ready, played) ← placeInHand s payer regular
  let triggering ← runActions ready [act (.playCard played)]
  let [trigger] := triggering.pendingTriggers | none
  let deciding ← resolveSingleTrigger triggering
  let choices := (if accept then [act (.pickShuffleCard (some spare))] else []) ++ [act (.pickShuffleCard none)]
  let settled ← runActions deciding choices
  let zone := settled.zone (.player payer .arsenal)
  return noTrigger.pendingTriggers.isEmpty && trigger.source == heroId &&
    (settled.zone .stack).length == 1 &&
    (if accept then zone.any (fun id => (settled.obj? id).any (·.faceDown) &&
        (settled.cardDefOf? id).any (·.id == goAgain.id))
      else zone.isEmpty && (settled.zone (.player payer .hand)).contains spare)

#guard [OUT.OUT_091, OUT.OUT_092].all fun hero =>
  hero.front.wfBool && [false, true].all (fun accept => riptideLoads hero accept == some true)

private def settle : Nat → GameState → Option GameState
  | 0, _ => none
  | fuel + 1, s => do
    let next := (legalActions s).find? fun action =>
      match action.kind with
      | .pickTriggerStart player => player == payer
      | .pickTrigger .. => true
      | .pass => !(s.zone .stack).isEmpty
      | _ => false
    match next with
    | none => some s
    | some step => settle fuel (← runActions s [step])

private def attacking (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s opponent card
  runActions s (other (.playCard id) :: passBoth.reverse ++ passBoth.reverse)

private def opposingReactionStep (s : GameState) (playing : CardDef) (react : Bool) : Option GameState := do
  let (s, response) ← placeInHand s opponent reaction
  let attack ← attacking s playing
  let ready ← runActions attack (act .defendDone :: passBoth.reverse)
  let changed ← if react then runActions ready (other (.playCard response) :: passBoth.reverse)
    else some ready
  runActions changed [other .pass]

private def playTrap (s : GameState) (id : ObjId) : Option GameState :=
  runActions s (act (.playCard id) :: passBoth)

private def collapse (goAgainAttack : Bool) (handSize : Nat) (riptide : Bool) : Option Bool := do
  let trap := OUT.OUT_103_B
  let hero := OUT.OUT_092
  let initial := fixture [hero, trap] opponent
  let s ← if riptide then (placeCard initial payer .hero hero).map Prod.fst else some initial
  let (s, id) ← load s trap
  let s ← (List.range 4).foldlM (fun state _ =>
    (placeCard state opponent .deck goAgain).map Prod.fst) s
  let s ← (List.range handSize).foldlM (fun state _ =>
    (placeInHand state opponent regular).map Prod.fst) s
  let started ← attacking s (if goAgainAttack then goAgain else regular)
  let ready ← runActions started (act .defendDone :: passBoth.reverse ++ [other .pass])
  let triggered ← playTrap ready id
  let finished ← settle 20 triggered
  let expectedHand := if goAgainAttack then handSize - 1 else handSize
  let fired := if goAgainAttack then (if riptide then 2 else 1) else 0
  return triggered.pendingTriggers.length == fired &&
    (finished.zone (.player opponent .hand)).length == expectedHand &&
    (finished.zone (.player opponent .graveyard)).length == (if goAgainAttack then handSize else 0) &&
    finished.lifeOf opponent == (if goAgainAttack && riptide then 29 else 30)

#guard [false, true].all fun qualifies => [0, 1, 3].all fun size =>
  [false, true].all fun hero => collapse qualifies size hero == some true

private def millTrap (trap : CardDef) (spike react : Bool) (deckSize : Nat) : Option Bool := do
  let (s, id) ← load (fixture [trap] opponent) trap
  let (s, _) ← placeCard s opponent .graveyard regular
  let s ← (List.range deckSize).foldlM (fun state _ =>
    (placeCard state opponent .deck regular).map Prod.fst) s
  let ready ← opposingReactionStep s regular react
  let triggered ← playTrap ready id
  let settled ← settle 16 triggered
  let sent := if react then min deckSize (if spike then 1 else 2) else 0
  return triggered.pendingTriggers.length == (if react then 1 else 0) &&
    (settled.zone (.player opponent .deck)).length == deckSize - sent &&
    (settled.zone (.player opponent .graveyard)).length ==
      sent + (ready.zone (.player opponent .graveyard)).length &&
    settled.lifeOf opponent == (if spike && react && deckSize > 0 then 28 else 30)

#guard [(OUT.OUT_104_B, true), (OUT.OUT_107_Y, false)].all fun (card, spike) =>
  [false, true].all fun react => [0, 1, 3].all fun size => millTrap card spike react size == some true

private def spellbaneAttack (card : CardDef) (bonus : Nat) : Option Bool := do
  let (s, _) ← placeCard (fixture [card]) payer .weapon bow
  let (s, id) ← placeInHand s payer card
  let prepared ← runActions s (act (.playCard id) :: passBoth)
  let (s, ammo) ← placeCard prepared payer .arsenal arrow
  let started ← runActions s (act (.playCard ammo) :: passBoth ++ passBoth)
  let link ← started.combat.bind CombatChain.activeLink?
  return (prepared.poolOf payer).actionPoints == 4 && linkAttackPower started link == 3 + bonus

private def spellbaneBlock (card : CardDef) (damage : Nat) : Option Bool := do
  let hero := OUT.OUT_092
  let (s, _) ← placeCard (fixture [hero, card] opponent) payer .hero hero
  let (s, block) ← placeInHand s payer card
  let s := { s with arcaneDamageThisTurn := [{ controller := opponent, target := payer, source := ⟨0⟩, amount := damage }] }
  let started ← attacking s regular
  let blocked ← runActions started [act (.defendCard block), act .defendDone]
  let finished ← settle 16 blocked
  let shields := (finished.zone (.player payer .permanent)).countP fun id =>
    (finished.cardDefOf? id).any (·.id == aegis.id)
  return shields == (if damage > 0 then 1 else 0) && finished.lifeOf opponent == (if damage > 0 then 29 else 30)

#guard [(PEN.PEN_089_R, 3), (PEN.PEN_090_Y, 2), (PEN.PEN_091_B, 1)].all fun (card, bonus) =>
  card.front.wfBool && spellbaneAttack card bonus == some true &&
    [0, 1, 3].all (fun amount => spellbaneBlock card amount == some true)

end FabTest.RiptideTraps
