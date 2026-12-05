module

import FabCards.EVR
import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.EVR
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.LiveAuraEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def illusionist : CardDef :=
  { id := ⟨"Fixture Illusionist attack"⟩
    front := {
      name := "Fixture Illusionist attack", types := [.action], subtypes := [.attack],
      supertypes := [.class_ .illusionist], cost := some { actionPoints := 1 },
      power := some 4, keywords := [.goAgain] } }

private def illusion : CardDef :=
  { id := ⟨"Fixture Illusionist non-attack"⟩
    front := {
      name := "Fixture Illusionist non-attack", types := [.action], supertypes := [.class_ .illusionist],
      cost := some { actionPoints := 1 }, keywords := [.goAgain] } }

private def act (p : PlayerId) (kind : ActionKind) : Action := ⟨.player p, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, illusionist, illusion]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3 }

private def pierce (earlierNegated : Bool) : Option Bool := do
  let card := EVR.EVR_143_B
  let (s, aura) ← placeCard (board card) payer .permanent card
  let (s, preparatory) ← placeInHand s payer (if earlierNegated then illusionist else illusion)
  let staged ← runActions s [act payer (.playCard preparatory)]
  let [prior] := staged.zone .stack | none
  let (s, _) ← moveObj staged prior (.player payer .graveyard) .top false
  let (s, hand) ← placeInHand { s with pending := [.priority payer 0], combat := none } payer illusionist
  let declaration ← runActions s [act payer (.playCard hand)]
  let [layer] := declaration.zone .stack | none
  let active ← runActions declaration passBoth
  let link ← active.combat.bind CombatChain.activeLink?
  let (gone, _) ← moveObj active aura (.player payer .graveyard) .top false
  let expected := if earlierNegated then 4 else 6
  return card.front.wfBool && (declaration.characteristics layer).any (·.power == some expected) &&
    linkAttackPower active link == expected.toNat && linkAttackPower gone link == 4

#guard pierce false == some true && pierce true == some true

private def fog (removeBeforeResolution : Bool) : Option Bool := do
  let card := UPR.UPR_190_Y
  let (s, aura) ← placeCard (board card) opponent .permanent card
  let (s, hand) ← placeInHand s payer illusion
  let staged ← runActions s [act payer (.playCard hand)]
  let [layer] := staged.zone .stack | none
  let ready ← if removeBeforeResolution then
      (moveObj staged aura (.player opponent .graveyard) .top false).map Prod.fst
    else some staged
  let finished ← runActions ready passBoth
  let (s, hand) ← placeInHand finished payer illusionist
  let attack ← runActions s (act payer (.playCard hand) :: passBoth)
  let link ← attack.combat.bind CombatChain.activeLink?
  return card.front.wfBool && (staged.characteristics layer).any (!·.keywords.contains .goAgain) &&
    (finished.poolOf payer).actionPoints == (if removeBeforeResolution then 3 else 2) &&
    linkHasKeyword attack link .goAgain

#guard fog false == some true && fog true == some true

private def fogExpires : Option Bool := do
  let card := UPR.UPR_190_Y
  let (s, aura) ← placeCard (board card) opponent .permanent card
  let (other, _) ← (advance 64 { s with phase := .startPhase, pending := [.actionPhaseStart payer] } []).toOption
  let (theirs, _) ← (advance 64 { other with
    active := some opponent, phase := .startPhase, pending := [.actionPhaseStart opponent] } []).toOption
  let resolved ← resolveSingleTrigger theirs
  return other.locate aura == some (.player opponent .permanent) &&
    resolved.locate aura == none && (resolved.zone (.player opponent .graveyard)).length == 1

#guard fogExpires == some true

end FabTest.LiveAuraEffects
