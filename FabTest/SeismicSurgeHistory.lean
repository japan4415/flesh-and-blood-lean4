module

import FabCards.MPG
import FabTest.CruSimulationFixtures
meta import FabCards.MPG
meta import FabTest.CruSimulationFixtures

namespace FabTest.SeismicSurgeHistory

open Fab FabCards FabTest.CruSimulationFixtures

private def attack : CardDef :=
  { id := ⟨"Fixture Seismic test attack"⟩
    front := {
      name := "Fixture Seismic test attack", types := [.action], subtypes := [.attack],
      cost := some { actionPoints := 1 }, power := some 6 } }

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, attack, WTR.WTR_075, WTR.WTR_043_R]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 8 }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def aftershock (card : CardDef) (seed : Nat) : Option Bool := do
  let initial := board card
  let token := WTR.WTR_075.id
  let s ← match seed with
    | 0 => some initial
    | 1 =>
      let previous := createTokens initial payer token 1
      let start := { previous with phase := .startPhase, pending := [.startPhaseWork payer, .actionPhaseStart payer] }
      let (offered, _) ← (advance 64 start []).toOption
      resolveSingleTrigger offered
    | _ =>
      let frame := Frame.run opponent ⟨0⟩ false [] [.prim (.createToken (.seated payer) token 1)]
      let (created, _) ← (advance 64 { initial with pending := frame :: initial.pending } []).toOption
      let [source] := created.zone (.player payer .permanent) | none
      let (removed, events) := destroyObject created source
      some (queueRuleEventTriggers removed events (before := some created))
  let (s, hand) ← placeInHand s payer card
  let attacking ← runActions s (act payer (.playCard hand) :: passBoth)
  let finished ← if seed == 0 then some attacking else resolveSingleTrigger attacking
  return card.front.wfBool && controlledPermanentCount s payer token == 0 &&
    s.tokensControlledThisTurn.contains (payer, token) == (seed != 0) &&
    !s.tokensControlledThisTurn.contains (opponent, token) &&
    controlledPermanentCount finished payer token == (if seed == 0 then 0 else 1)

#guard [MPG.MPG_035_R, MPG.MPG_036_Y, MPG.MPG_037_B].all fun card =>
  [0, 1, 2].all fun seed => aftershock card seed == some true

private def crash (card : CardDef) (reveal : Bool) : Option Bool := do
  let (s, attacking) ← placeInHand (board card) payer attack
  let (s, defending) ← placeInHand s opponent card
  let (s, witness) ← placeInHand s opponent WTR.WTR_043_R
  let (s, other) ← placeInHand s opponent attack
  let offered ← runActions s (act payer (.playCard attacking) :: passBoth ++ passBoth)
  let defended ← runActions offered [act opponent (.defendCard defending), act opponent .defendDone]
  let choice ← resolveSingleTrigger defended
  let chosen ← if reveal then runActions choice [act opponent (.pickShuffleCard (some witness))] else some choice
  let (finished, events) ← (step 64 chosen (act opponent (.pickShuffleCard none))).toOption
  return card.front.wfBool && (legalActions choice).contains (act opponent (.pickShuffleCard (some witness))) &&
    !(legalActions choice).contains (act opponent (.pickShuffleCard (some other))) &&
    finished.locate witness == some (.player opponent .hand) &&
    events.contains (.revealed opponent witness WTR.WTR_043_R.id) == reveal &&
    controlledPermanentCount finished opponent WTR.WTR_075.id == (if reveal then 1 else 0)

#guard [MPG.MPG_109_R, MPG.MPG_110_Y, MPG.MPG_111_B].all fun card =>
  crash card true == some true && crash card false == some true

private def sunkwater (card : CardDef) (slot : ZoneKind) (faceDown : Bool) : Option Bool := do
  let (s, attacking) ← placeInHand (board card) payer attack
  let (s, equipment) ← placeCard s opponent slot card
  let (s, stocked) ← placeCard s opponent .arsenal attack
  let (s, top) ← placeCard s opponent .deck WTR.WTR_043_R
  let s := updateSingleObject s stocked fun obj => { obj with faceDown }
  let openDefense ← runActions s (act payer (.playCard attacking) :: passBoth ++ passBoth)
  let defended ← runActions openDefense [act opponent (.defendCard equipment), act opponent .defendDone]
  let choice ← resolveSingleTrigger defended
  let finished ← if faceDown then some choice else
    runActions choice [act opponent (.pickShuffleCard (some stocked)), act opponent (.pickShuffleCard none)]
  let link ← finished.combat.bind CombatChain.activeLink?
  let defense := card.front.defense.getD 0
  return card.front.wfBool && linkTotalDefense finished link == (defense + if faceDown then 0 else 1).toNat &&
    (finished.locate stocked == some (.player opponent .arsenal)) == faceDown &&
    (finished.locate top == some (.player opponent .deck)) == faceDown &&
    (finished.zone (.player opponent .hand)).length == (if faceDown then 0 else 1)

#guard [(MPG.MPG_114, .head), (MPG.MPG_115, .chest), (MPG.MPG_116, .arms), (MPG.MPG_117, .legs)].all
  fun (card, slot) => sunkwater card slot true == some true && sunkwater card slot false == some true

end FabTest.SeismicSurgeHistory
