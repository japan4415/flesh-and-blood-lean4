module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenCloakCounters

open Fab FabCards FabTest.CruSimulationFixtures

private def strike (name : String) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], color := some color, power := some 4,
      defense := some 3, cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def attacker := strike "Fixture red attack" .red
private def defender := strike "Fixture blue defender" .blue

private def helmet : CardDef :=
  { id := ⟨"Fixture ordinary helmet"⟩
    front := { name := "Fixture ordinary helmet", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [attacker, defender, helmet]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4, chi := 3 }

private def hidden (s : GameState) (id : ObjId) : Bool := (s.obj? id).any (·.faceDown)

private def rippling (take : Bool) : Option Bool := do
  let card := PEN.PEN_265
  let (s, gear) ← placeCard (board [card]) payer .arms card
  let s := updateSingleObject s gear Object.conceal
  let (s, defending) ← placeInHand s opponent defender
  let (s, one) ← placeInHand s payer attacker
  let (s, two) ← placeInHand s payer attacker
  let defendPhase ← runActions s (act (.playCard one) :: passBoth ++ passBoth)
  let declared ← runActions defendPhase [other (.defendCard defending), other .defendDone]
  let settled ← runActions declared (passBoth ++ passBoth ++ passBoth)
  let previous ← settled.combat.bind CombatChain.activeLink?
  let next ← runActions settled (act (.playCard two) :: passBoth)
  let choosing ← runActions next (act (.activateAbility gear 0) :: passBoth)
  let .chooseModal _ _ _ _ choices _ :: _ := choosing.pending | none
  let slot ← choices.findIdx? fun option =>
    match option with
    | .prim (.returnChosenDefendingCard _ true link) => link == some previous.linkId
    | _ => false
  let done ← runActions choosing [act (.pickMode (if take then slot else 0))]
  return card.front.wfBool && !hidden done gear && (done.poolOf payer).chi == 0 &&
    (done.zone (.player opponent .hand)).any (fun id => (done.cardDefOf? id).any (·.id == defender.id)) == take

#guard [true, false].all fun take => rippling take == some true

private def kimono : Option Bool := do
  let card := PEN.PEN_266
  let (s, gear) ← placeCard (board [card]) payer .chest card
  let s := updateSingleObject s gear Object.conceal
  let paid ← runActions s [act (.activateAbility gear 0)]
  let resolved ← runActions paid passBoth
  let starting := { resolved with pending := [.startPhaseWork payer, .actionPhaseStart payer, .priority payer 0] }
  let (queued, _) ← (advance 64 starting []).toOption
  let [trigger] := queued.pendingTriggers | none
  let destroyed ← runActions queued [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  return card.front.wfBool && !hidden paid gear && (paid.characteristics gear).any (·.defense == some 1) &&
    (resolved.obj? gear).any (fun obj => obj.counterCount .plusOneDefense == 1) &&
    (resolved.characteristics gear).any (·.defense == some 2) && (destroyed.locate gear).isNone

#guard kimono == some true

private def recede (x : Nat) : Option Bool := do
  let card := PEN.PEN_268_B
  let (s, arms) ← placeCard (board [card, PEN.PEN_265, PEN.PEN_266]) payer .arms PEN.PEN_265
  let (s, chest) ← placeCard s payer .chest PEN.PEN_266
  let (s, head) ← placeCard s payer .head helmet
  let (s, hand) ← placeInHand s payer card
  let choices ← runActions s ([act (.playCard hand), act (.pickVariableResources (some x))] ++ passBoth)
  let done ← if x == 0 then some choices else do
    let .chooseModal _ _ _ _ modes _ :: _ := choices.pending | none
    let index ← modes.findIdx? fun effect =>
      match effect with
      | .prim (.concealPublicCards (.finish _ selected)) => selected == [arms]
      | .prim (.concealPublicCards (.choose _ selected)) => selected == [arms]
      | _ => false
    runActions choices [act (.pickMode index)]
  return card.front.wfBool && hidden done arms == (x != 0) &&
    hidden done chest == (x >= 2) && !hidden done head && (done.poolOf payer).resources == 8 - x

#guard [0, 1, 2].all fun x => recede x == some true

end FabTest.PenCloakCounters
