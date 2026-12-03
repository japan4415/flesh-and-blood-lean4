module

import FabCards.DTD
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.FigmentAwakening

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R
private def yellow := FabCards.MON.MON_015_Y
private def spectral := FabCards.MON.Meta.MON_104_meta
private def figments := [DTD.DTD_005_Y, DTD.DTD_006_Y, DTD.DTD_007_Y, DTD.DTD_008_Y,
  DTD.DTD_009_Y, DTD.DTD_010_Y, DTD.DTD_011_Y, DTD.DTD_012_Y]

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[plain, yellow, spectral, DYN.DYN_244, DTD.DTD_232] ++ cards⟩,
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase,
      pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 3, resources := 12 }

private def act (choice : ActionKind) : Action := ⟨.player payer, choice⟩
private def choose (choice : Option ObjId) : Action := act (.pickShuffleCard choice)

private def resolveEntry (s : GameState) (target : Option ObjId) : Option GameState := do
  let [trigger] := s.pendingTriggers | none
  runActions s ([act (.pickTriggerStart payer), act (.pickTrigger trigger.id none target)] ++ passBoth)

private def frontFace (card : CardDef) : Option Bool := do
  let prism := DTD.DTD_001
  let (s, rival) ← placeCard (board [card, prism]) opponent .hero prism
  let (s, concealed) ← placeCard s opponent .banished plain
  let (s, recovery) ← placeCard s payer .graveyard yellow
  let (s, played) ← placeInHand s payer card
  let entered ← runActions s (act (.playCard played) :: passBoth)
  let permanent ← (entered.zone (.player payer .permanent)).head?
  let effect ← resolveEntry entered (if card.id == DTD.DTD_008_Y.id then some rival else none)
  let result ←
    if card.id == DTD.DTD_006_Y.id then runActions effect [act (.pickMode 1)]
    else if card.id == DTD.DTD_009_Y.id then runActions effect [choose (some recovery), choose none]
    else some effect
  let works :=
    if card.id == DTD.DTD_005_Y.id then controlledPermanentCount result payer DYN.DYN_244.id == 1
    else if card.id == DTD.DTD_006_Y.id then (result.obj? concealed).any (·.faceDown)
    else if card.id == DTD.DTD_007_Y.id then controlledPermanentCount result payer spectral.id == 1
    else if card.id == DTD.DTD_008_Y.id then result.lifeOf opponent == 39
    else if card.id == DTD.DTD_009_Y.id then
      ((result.zone (.player payer .deck)).head?.bind result.cardDefOf?).any (·.id == yellow.id)
    else if card.id == DTD.DTD_010_Y.id then result.activeEffects.any (·.op == .grantKeyword .dominate)
    else if card.id == DTD.DTD_011_Y.id then
      result.activeEffects.any (fun e => e.target == .matchingOpposingCards payer .attackAction &&
        e.op == .addPower (-1) && e.duration == .thisTurn)
    else controlledPermanentCount result payer DTD.DTD_232.id == 1
  return card.wfBool && (result.obj? permanent).any (·.faceState == .front) &&
    (result.objectFace? permanent).any (fun f => f.hasSubtype .figment && !f.hasSubtype .ally) && works

#guard figments.all fun card => frontFace card == some true

private def awakenAndAttack (card : CardDef) (paySoul : Bool) : Option Bool := do
  let prism := DTD.DTD_002
  let (s, hero) ← placeCard (board [prism, card]) payer .hero prism
  let (s, rival) ← placeCard s opponent .hero prism
  let (s, nonFigment) ← placeCard s opponent .permanent card
  let (s, figment) ← placeCard s payer .permanent card
  let (s, firstSoul) ← placeCard s payer .soul plain
  let (s, secondSoul) ← placeCard s payer .soul plain
  let (s, conceal) ← placeCard s opponent .banished plain
  let (s, recovery) ← placeCard s payer .graveyard yellow
  let (s, _) ← placeCard s payer .deck plain
  let (s, _) ← placeCard s payer .deck plain
  let prepare (id : ObjId) := act (.activateAbility hero 1 (some id))
  let declared ← runActions s [prepare figment, choose (some firstSoul), choose none]
  let awake ← runActions declared passBoth
  let awakened := (awake.obj? figment).any (·.faceState == .back) &&
    (awake.characteristics figment).any (fun f => f.subtypes.contains .ally && f.keywords.contains (.ward 4))
  let attacking ← runActions awake (act (.activateAbility figment 0) :: passBoth)
  let offered ← resolveEntry attacking (if card.id == DTD.DTD_008_Y.id then some rival else none)
  let resolved ← runActions offered ((if paySoul then [choose (some secondSoul)] else []) ++ [choose none])
  let result ←
    if !paySoul then some resolved
    else if card.id == DTD.DTD_006_Y.id then do
      let .chooseModal _ _ _ _ options _ :: _ := resolved.pending | none
      let index ← options.findIdx? fun option =>
        match option with
        | .prim (.concealPublicCards (.finish _ selected)) => selected.contains conceal
        | _ => false
      runActions resolved [act (.pickMode index)]
    else if card.id == DTD.DTD_009_Y.id then runActions resolved [choose (some recovery), choose none]
    else some resolved
  let rewarded :=
    if card.id == DTD.DTD_005_Y.id then (result.zone (.player payer .hand)).length == 2
    else if card.id == DTD.DTD_006_Y.id then
      (result.zone (.player opponent .banished)).any (fun id => (result.obj? id).any (·.faceDown))
    else if card.id == DTD.DTD_007_Y.id then controlledPermanentCount result payer spectral.id == 2
    else if card.id == DTD.DTD_008_Y.id then result.lifeOf opponent == 38
    else if card.id == DTD.DTD_009_Y.id then
      ((result.zone (.player payer .deck)).head?.bind result.cardDefOf?).any (·.id == yellow.id)
    else if card.id == DTD.DTD_010_Y.id then
      (result.combat.bind CombatChain.activeLink?).any fun link => linkHasKeyword result link .dominate
    else if card.id == DTD.DTD_011_Y.id then result.activeEffects.any
      (fun e => e.target == .matchingOpposingCards payer .attackAction && e.duration == .untilStartOfNextTurn)
    else (result.obj? figment).any (fun obj => obj.counterCount .plusOnePower == 1)
  let (away, reset) ← moveRuleObj result figment (.player payer .graveyard)
  return awakened && !(legalActions s).contains (prepare nonFigment) &&
    awake.locate firstSoul == none && (result.locate secondSoul).isNone == paySoul &&
    rewarded == paySoul && (away.obj? reset).any (·.faceState == .front)

#guard figments.all fun card => [true, false].all fun paySoul => awakenAndAttack card paySoul == some true

private def soulSearch (prism : CardDef) (actionPhase isHerald accept : Bool) : Option Bool := do
  let figment := DTD.DTD_005_Y
  let (s, hero) ← placeCard (board [prism, figment]) payer .hero prism
  let (s, deckFigment) ← placeCard s payer .deck figment
  let soulCard := if isHerald then yellow else plain
  let (s, card) ← placeInHand s payer soulCard
  let move := Frame.run payer hero false [] [.prim (.moveCard (.declared card) .soul .top false)]
  let s := { s with phase := if actionPhase then .actionPhase else .endPhase, pending := move :: .flushTriggers :: s.pending }
  let (triggered, _) ← (advance 64 s []).toOption
  if !(actionPhase && isHerald) then return triggered.pendingTriggers.isEmpty
  let offered ← resolveSingleTrigger triggered
  let selected ← runActions offered [act (.pickMay accept)]
  let searched ← if !accept then some selected
    else runActions selected [choose (some deckFigment), choose none]
  let final ← match searched.pending.head? with
    | some (.chanceShuffle _) =>
      runActions searched [⟨.chance, .shuffleOrder (searched.zone (.player payer .deck))⟩]
    | _ => some searched
  return prism.wfBool && controlledPermanentCount final payer figment.id == (if accept then 1 else 0)

#guard [DTD.DTD_001, DTD.DTD_002].all fun prism => [true, false].all fun duringAction =>
  [true, false].all fun herald => [true, false].all fun accept => soulSearch prism duringAction herald accept == some true

private def attendant (removeTarget : Bool) : Option Bool := do
  let card := SUP.SUP_265_Y
  let angel := DTD.DTD_012_Y
  let (s, played) ← placeInHand (board [card, angel]) payer card
  let (s, friend) ← placeCard s payer .permanent angel
  let (s, rival) ← placeCard s opponent .permanent angel
  let choosing ← runActions s [act (.playCard played)]
  let target (id : ObjId) := act (.pickObjectTarget id)
  let payment ← runActions choosing [target friend]
  let waiting ← if removeTarget then (moveRuleObj payment friend (.player payer .graveyard)).map Prod.fst
    else some payment
  let result ← runActions waiting passBoth
  return card.wfBool && !(legalActions choosing).contains (target rival) &&
    (result.obj? friend).any (·.faceState == .back) == !removeTarget &&
    (result.zone (.player payer .soul)).any (fun id => (result.cardDefOf? id).any (·.id == card.id)) &&
    (result.poolOf payer).actionPoints == 3

#guard [true, false].all fun removeTarget => attendant removeTarget == some true

end FabTest.FigmentAwakening
