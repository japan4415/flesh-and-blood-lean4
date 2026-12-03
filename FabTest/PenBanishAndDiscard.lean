module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenBanishAndDiscard

open Fab FabCards FabTest.CruSimulationFixtures

private def aura : CardDef :=
  { id := ⟨"Fixture discarded aura"⟩
    front := { name := "Fixture discarded aura", types := [.action], subtypes := [.aura] } }

private def instant : CardDef :=
  { id := ⟨"Fixture instant"⟩
    front := { name := "Fixture instant", types := [.instant], cost := some {} } }

private def strike : CardDef :=
  { id := ⟨"Fixture attack"⟩
    front := {
      name := "Fixture attack", types := [.action], subtypes := [.attack], power := some 4,
      cost := some { actionPoints := 1 } } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, aura, instant, strike, ELE.ELE_110]⟩,
    active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 40).setPool payer { resources := 8, actionPoints := 4 }

private def fellingsong (card : CardDef) (take : Bool) : Option Bool := do
  let (s, eligible) ← placeCard (board card) payer .graveyard aura
  let (s, wrong) ← placeCard s payer .graveyard instant
  let (s, rival) ← placeCard s opponent .graveyard aura
  let (s, inHand) ← placeInHand s payer card
  let aiming ← if card.front.hasSubtype .attack then do
    let attack ← runActions s (act (.playCard inHand) :: passBoth)
    let [trigger] := attack.pendingTriggers | none
    runActions attack [act (.pickTriggerStart payer), act (.pickTrigger trigger.id (some opponent))]
    else do
      let (s, attack) ← placeInHand s opponent strike
      let s := { (s.setPool opponent { actionPoints := 1 }) with
        active := some opponent, pending := [.priority opponent 0] }
      let declared ← runActions s ([⟨.player opponent, .playCard attack⟩] ++
        passBoth.reverse ++ passBoth.reverse ++ [act .defendDone] ++ passBoth.reverse)
      runActions declared [⟨.player opponent, .pass⟩, act (.playCard inHand), act (.pickHeroTarget opponent)]
  let choosing ← runActions aiming passBoth
  let choices := legalActions choosing
  let moves := if take then [act (.pickShuffleCard (some eligible))] else []
  let done ← runActions choosing (moves ++ [act (.pickShuffleCard none)])
  return card.front.wfBool && choices.contains (act (.pickShuffleCard (some eligible))) &&
    !choices.contains (act (.pickShuffleCard (some wrong))) &&
    !choices.contains (act (.pickShuffleCard (some rival))) &&
    done.lifeOf opponent == (if take then 39 else 40) &&
    (done.zone (.player payer .banished)).length == (if take then 1 else 0)

#guard [PEN.PEN_100_R, PEN.PEN_101_Y, PEN.PEN_102_B, PEN.PEN_103_R, PEN.PEN_104_Y, PEN.PEN_105_B].all
  fun card => [true, false].all fun take => fellingsong card take == some true

private def astravolt (accept : Bool) : Option Bool := do
  let card := PEN.PEN_241_R
  let (s, matching) ← placeInHand (board card) payer instant
  let (s, wrong) ← placeInHand s payer aura
  let (s, _) ← placeCard s payer .deck aura
  let (s, inHand) ← placeInHand s payer card
  let attacked ← runActions s (act (.playCard inHand) :: passBoth)
  let offered ← resolveSingleTrigger attacked
  let choosing ← runActions offered [act (.pickMay accept)]
  let done ← if accept then runActions choosing [act (.pickDiscardCard matching)] else some choosing
  return card.front.wfBool && !(legalActions choosing).contains (act (.pickDiscardCard wrong)) &&
    (done.zone (.player payer .deck)).isEmpty == accept &&
    (done.zone (.player payer .permanent)).any (fun id => (done.cardDefOf? id).any (·.id == ELE.ELE_110.id)) == accept

#guard [false, true].all fun accept => astravolt accept == some true

end FabTest.PenBanishAndDiscard
