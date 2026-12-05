module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.BurdensOfThePast

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Burdens of the Past fixture hero"⟩
  front := { name := "Fixture Hero", types := [.hero] } }

private def defense (name : String) : CardDef := {
  id := ⟨"Burdens fixture " ++ name⟩
  front := { name, types := [.defenseReaction], cost := some {}, defense := some 2 } }

private def matching := defense "Fixture Defense"
private def different := defense "Distinct Defense"

private def instant : CardDef := {
  id := ⟨"Burdens fixture instant with a matching name"⟩
  front := { name := "Fixture Defense", types := [.instant], cost := some {} } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[OUT.OUT_187_B, hero, matching, different, instant]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def restricted (s : GameState) (player : PlayerId) (id : ObjId) : Bool :=
  s.isCardNameRestricted id (forPlay := true) (announcing := some player)

private def scenario (n : Nat) : Option Bool := do
  let (s, _) ← placeCard board opponent .hero hero
  let (s, _) ← placeCard s payer .hero hero
  let (s, same) ← placeInHand s opponent matching
  let (s, other) ← placeCard s opponent .arsenal different
  let (s, unblocked) ← placeInHand s opponent instant
  let (s, own) ← placeInHand s payer matching
  let (s, grave) ← placeCard s opponent .graveyard matching
  let s ← (List.range (n - 1)).foldlM (fun state _ =>
    (placeCard state opponent .graveyard (defense "Distinct Defense")).map Prod.fst) s
  let (s, _) ← placeCard s payer .deck instant
  let (s, card) ← placeInHand s payer OUT.OUT_187_B
  let ready ← runActions s ([act (.playCard card), act (.pickHeroTarget opponent)] ++ passBoth)
  let (emptied, _) ← moveObj ready grave (.player opponent .deck) .top
  return OUT.OUT_187_B.wfBool && restricted ready opponent same && restricted ready opponent other &&
    !restricted ready opponent unblocked && !restricted ready payer own && !restricted emptied opponent same &&
    !restricted ready.finishTurnEffects opponent same && (ready.poolOf payer).actionPoints == 1 &&
    (ready.zone (.player payer .hand)).length == (if n == 10 then 2 else 1)

#guard scenario 9 == some true
#guard scenario 10 == some true

end FabTest.BurdensOfThePast
