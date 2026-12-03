module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ConcealChoiceSimulations

open Fab FabTest.CruSimulationFixtures

private def harvest := FabCards.IAR.IAR_121_Y
private def shadow := FabCards.IAR.IAR_115_R
private def ordinary := FabCards.WTR.WTR_203_R
private def chant := FabCards.ARC.runechantToken

private def board (source : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[source, shadow, ordinary, chant]⟩,
      phase := .actionPhase, active := some payer, turn := 4,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { resources := 4, actionPoints := 1 }

private def options (s : GameState) : List Effect :=
  match s.pending with
  | .chooseModal _ _ _ _ choices _ :: _ => choices
  | _ => []

private def select (s : GameState) (id : ObjId) : Option GameState := do
  let idx ← (options s).findIdx? (fun
    | .prim (.banishedCardEffect (.chooseToConceal _ selected)) => selected.getLast? == some id
    | .prim (.banishedCardEffect (.concealChosen choice selected)) =>
      (!choice.optional || selected.length == choice.limit) && selected.getLast? == some id
    | _ => false)
  runActions s [⟨.player payer, .pickMode idx⟩]

private def hidden (s : GameState) (id : ObjId) : Bool := (s.obj? id).any (·.faceDown)

private def repentance (equipment : CardDef) (zone : ZoneKind) : Option Bool := do
  let (s, first) ← placeCard (board equipment) payer .banished shadow
  let (s, second) ← placeCard s payer .banished shadow
  let (s, rejected) ← placeCard s payer .banished ordinary
  let (s, foreign) ← placeCard s opponent .banished shadow
  let (s, source) ← placeCard s payer zone equipment
  let waiting ← runActions s (⟨.player payer, .activateAbility source 0⟩ :: passBoth)
  let resolved ← select waiting first
  return (options waiting).length == 2 && (waiting.locate source).isNone &&
    (select waiting rejected).isNone && (select waiting foreign).isNone &&
    hidden resolved first && !hidden resolved second && !hidden resolved rejected &&
    !hidden resolved foreign && resolved.locate first == some (.player payer .banished)

#guard repentance FabCards.IAR.IAR_161 .head == some true
#guard repentance FabCards.IAR.IAR_162 .chest == some true
#guard repentance FabCards.IAR.IAR_163 .legs == some true

private def selectiveHarvest : Option Bool := do
  let (s, first) ← placeCard (board harvest) payer .banished shadow
  let (s, second) ← placeCard s payer .banished ordinary
  let (s, third) ← placeCard s payer .banished shadow
  let (s, untouched) ← placeCard s payer .banished shadow
  let (s, excluded) ← placeCard s payer .banished ordinary
  let s := updateSingleObject s excluded (fun card => { card with faceDown := true })
  let (s, source) ← placeInHand s payer harvest
  let started ← runActions s (⟨.player payer, .playCard source⟩ :: passBoth)
  let (declined, _) ← (step 64 started ⟨.player payer, .pickMode 0⟩).toOption
  let one ← select started first
  let two ← select one second
  let resolved ← select two third
  return (select started excluded).isNone && (select one first).isNone &&
    !hidden one first && !hidden two second && !hidden declined first &&
    controlledPermanentCount declined payer chant.id == 0 &&
    [first, second, third].all (hidden resolved) && !hidden resolved untouched &&
    controlledPermanentCount resolved payer chant.id == 2 &&
    resolved.zone (.player payer .banished) == [excluded, untouched, third, second, first]

#guard selectiveHarvest == some true

private def six : CardDef :=
  { ordinary with id := ⟨"reveal-six-power-fixture"⟩, front := { ordinary.front with power := some 6 } }

private def rocktop (source : CardDef) (bonus : Nat) (matchTop : Bool) : Option Bool := do
  let initial := board source
  let s := { initial with cards := ⟨six :: initial.cards.cards⟩ }
  let (s, afterTop) ← placeCard s payer .deck ordinary
  let (s, top) ← placeCard s payer .deck (if matchTop then six else ordinary)
  let (s, nextAttack) ← placeInHand s payer ordinary
  let (s, payment) ← placeInHand s payer source
  let ready ← runActions s (⟨.player payer, .playCard payment⟩ :: passBoth)
  let attacking ← runActions ready (⟨.player payer, .playCard nextAttack⟩ :: (passBoth ++ passBoth))
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (ready.zone (.player payer .deck) == if matchTop then [top, afterTop] else [afterTop, top]) &&
    linkAttackPower attacking link == 4 + bonus &&
    linkHasKeyword attacking link .overpower == matchTop

#guard [true, false].all fun matchTop =>
  rocktop FabCards.IAR.IAR_044_R 4 matchTop == some true &&
  rocktop FabCards.IAR.IAR_045_Y 3 matchTop == some true &&
  rocktop FabCards.IAR.IAR_046_B 2 matchTop == some true

end FabTest.ConcealChoiceSimulations
