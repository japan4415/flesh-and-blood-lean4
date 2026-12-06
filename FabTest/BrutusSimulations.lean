module

import FabCards.PRM.JDG
import FabCards.HVY
import FabCards.ARD.AIO
import FabTest.CruSimulationFixtures
meta import FabCards.PRM.JDG
meta import FabCards.HVY
meta import FabCards.ARD.AIO
meta import FabTest.CruSimulationFixtures

/-!
# Tests: Brutus allows Clash cards of any class and chooses a fully failed Clash winner
-/

namespace FabTest.BrutusSimulations

open Fab FabTest.CruSimulationFixtures

private def brutus := FabCards.PRM.JDG.JDG_024

private def clashCard := FabCards.HVY.HVY_157_R

private def offClassCard : CardDef :=
  { id := ⟨"brutus-off-class"⟩
    front := { name := "Brutus off class", supertypes := [.class_ .brute], types := [.action],
               cost := some {} } }

private def revealCard (power : Int) : CardDef :=
  { id := ⟨"brutus-reveal"⟩
    front := { name := "Brutus reveal", types := [.action], subtypes := [.attack], power := some power } }

private def opponentHero : CardDef :=
  { id := ⟨"brutus-opponent-hero"⟩
    front := { name := "Fixture Hero", types := [.hero], life := some 20, intellect := some 4 } }

private def act (player : PlayerId) (kind : ActionKind) : Action := ⟨.player player, kind⟩

/-- Brutus lets an off-class Clash card into the deck, but not an unrelated off-class card. -/
private def deckAllowed : Bool :=
  let db : CardDB := ⟨[brutus, clashCard, offClassCard]⟩
  let heroDef := brutus
  decide (CardAllowedForHero db heroDef clashCard.id) && !decide (CardAllowedForHero db heroDef offClassCard.id)

private def clashBoard : GameState :=
  let db : CardDB := ⟨[brutus, opponentHero, revealCard 2]⟩
  let s : GameState :=
    { config := .ccDuel, cards := db, active := some payer, turn := 4, phase := .actionPhase
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  (s.setLife payer 20).setLife opponent 20

/-- A tied Clash offers the Adjudicator a winner choice before any failure is recorded. -/
private def clashTie : Option Bool := do
  let (s, _hero) ← placeCard clashBoard payer .hero brutus
  let (s, _opponentHero) ← placeCard s opponent .hero opponentHero
  let (s, _first) ← placeCard s payer .deck (revealCard 2)
  let (s, _second) ← placeCard s opponent .deck (revealCard 2)
  let (after, _, frames) := execPrim s payer ⟨0⟩ [] (.clash .opposingHero .noAward false none none)
  let offered ← (advance 64 { after with pending := frames ++ after.pending } []).toOption.map Prod.fst
  return offered.pending.any fun frame =>
    match frame with
    | .chooseModal _ _ _ _ _ (some chooser) => chooser == payer
    | _ => false

#guard deckAllowed
#guard clashTie == some true

end FabTest.BrutusSimulations
