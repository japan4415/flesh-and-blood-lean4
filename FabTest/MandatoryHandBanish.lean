module

import FabCards.PEN
import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.MandatoryHandBanish

open Fab FabCards FabTest.CruSimulationFixtures

private def payment (name : String) (talents : List Talent := []) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], supertypes := talents.map Supertype.talent
      color := some .blue, pitch := some 3, defense := some 20 } }

private def board (card : CardDef) (stock : List CardDef) (resources : Nat) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨card :: IAR.IAR_222 :: stock⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defAct (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def elemental (talents : List Talent) : Option Bool := do
  let card := PEN.PEN_205_R
  let paidCard := payment "Elemental Strike payment" talents
  let (s, attack) ← placeInHand (board card [paidCard] 0) payer card
  let (ready, target) ← placeInHand s payer paidCard
  let play := act (.playCard attack)
  let pick := act (.pickHandCostCard target)
  let selecting ← runActions ready [play]
  let cancelled ← runActions selecting [act .cancelPlay]
  let attacking ← runActions selecting (pick :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let banished := attacking.zone (.player payer .banished)
  return card.wfBool && !(legalActions s).contains play && (legalActions selecting).contains pick &&
    cancelled.zone (.player payer .hand) == ready.zone (.player payer .hand) &&
    cancelled.poolOf payer == ready.poolOf payer &&
    banished.any (fun id => (attacking.cardDefOf? id).any (·.id == paidCard.id)) &&
    linkAttackPower attacking link == (if talents.contains .earth then 7 else 5) &&
    linkHasKeyword attacking link .goAgain == talents.contains .lightning &&
    linkHasKeyword attacking link .dominate == talents.contains .ice

#guard [[], [Talent.earth], [.lightning], [.ice], [.earth, .lightning, .ice]].all fun talents =>
  elemental talents == some true

private def harbinger (shadow blocked : Bool) : Option Bool := do
  let card := IAR.IAR_170_R
  let reserved := payment "Harbinger banishment" (if shadow then [.shadow] else [])
  let resource := payment "Harbinger pitch"
  let (s, attack) ← placeInHand (board card [reserved, resource] 5) payer card
  let (s, paid) ← placeInHand s payer reserved
  let (s, pitch) ← placeInHand s payer resource
  let (s, guardCard) ← placeInHand s opponent resource
  let ready ← runActions s [act (.playCard attack), act (.pitchCard pitch)]
  let attacking ← runActions ready (act (.pickHandCostCard paid) :: passBoth ++ passBoth)
  let defense := if blocked then [defAct (.defendCard guardCard)] else []
  let hit ← runActions attacking (defense ++ [defAct .defendDone] ++ passBoth ++ passBoth)
  let awarded := shadow && !blocked
  let finished ← if awarded then resolveSingleTrigger hit else some hit
  return card.wfBool && hit.lifeOf opponent == (if blocked then 40 else 27) &&
    (finished.zone (.player payer .banished)).length == 1 &&
    controlledPermanentCount finished payer IAR.IAR_222.id == (if awarded then 2 else 0)

#guard [false, true].all fun shadow => [false, true].all fun blocked => harbinger shadow blocked == some true

private def reserveLastHandCard : Option Bool := do
  let card := IAR.IAR_170_R
  let resource := payment "One card cannot be pitched and banished"
  let (s, attack) ← placeInHand (board card [resource] 5) payer card
  let (s, last) ← placeInHand s payer resource
  let play := act (.playCard attack)
  if !(legalActions s).contains play then return true
  let done ← runActions s [play]
  return !(legalActions done).contains (act (.pitchCard last))

#guard reserveLastHandCard == some true

end FabTest.MandatoryHandBanish
