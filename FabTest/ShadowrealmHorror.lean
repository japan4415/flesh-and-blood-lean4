module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowrealmHorror

open Fab FabCards FabTest.CruSimulationFixtures

private def horror := MST.MST_236_R

private def feed (name : String) (power : Int) : CardDef := {
  id := ⟨name⟩, front := {
    name, types := [.action], subtypes := [.attack], cost := some { actionPoints := 1 }
    power := some power, defense := some 3, color := some .red, pitch := some 1 } }

private def large := feed "Shadowrealm Large" 6
private def small := feed "Shadowrealm Small" 5

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[horror, large, small]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2, resources := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (card : Option ObjId) : Action := act (.pickShuffleCard card)

private def finishAttack (s : GameState) : Option GameState := do
  let attacking ← runActions s (passBoth ++ passBoth)
  runActions attacking (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth ++ passBoth)

private def scenario (strong : Nat) : Option Bool := do
  let (s, spell) ← placeInHand board payer horror
  let extra := (legalActions s).contains (act (.playCard spell))
  let (s, grave) ← ([large, large, large, small, small, small].foldlM (fun (state, ids) defn => do
    let (state, id) ← placeCard state payer .graveyard defn
    pure (state, ids ++ [id])) (s, []))
  let (s, previously) ← placeCard s payer .banished large
  let declared ← runActions s [act (.playCard spell)]
  let .chanceShuffle source :: _ := declared.pending | none
  let sampled := grave.take strong ++ (grave.drop 3).take (3 - strong)
  let shuffled ← runActions declared [⟨.chance, .shuffleOrder (sampled ++ grave.filter (!sampled.contains ·))⟩]
  let .chooseShuffleCards player 3 candidates [] false _ :: _ := shuffled.pending | none
  let ordered ← runActions shuffled (sampled.reverse.map (pick ∘ some))
  let paid ← runActions ordered [pick none]
  let layer ← (paid.zone .stack).head?
  let attacking ← runActions paid (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let recent := (paid.zone (.player payer .banished)).filter (· != previously)
  let permitted := recent.countP (canPlayFromBanished paid payer ·)
  let consumed ← if strong == 3 then do
      let ready ← finishAttack paid
      let first :: others := recent | none
      let played ← runActions ready [act (.playCard first)]
      pure (!(others.any (canPlayFromBanished played payer ·)) &&
        !played.activeEffects.any (·.op == .allowOneBanishedPlay))
    else pure true
  return horror.wfBool && horror.front.keywords.contains .bloodDebt &&
    !extra && source == .player payer .graveyard && player == payer && candidates == sampled &&
    recent.length == 3 && (paid.effectCostBanishedForCard layer).countP (cardFaceMatches { minPower := some 6 }) == strong &&
    linkAttackPower attacking link == (if strong == 0 then 6 else 7) &&
    linkHasKeyword attacking link .goAgain == (strong ≥ 2) &&
    permitted == (if strong == 3 then 3 else 0) && !canPlayFromBanished paid payer previously && consumed

#guard scenario 0 == some true
#guard scenario 1 == some true
#guard scenario 2 == some true
#guard scenario 3 == some true

end FabTest.ShadowrealmHorror
