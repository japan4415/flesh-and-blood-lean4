module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.LongdrawHalfGlove

open Fab FabCards FabTest.CruSimulationFixtures

private def fixture (name : String) (arrow : Bool := false) : CardDef :=
  { id := ⟨name⟩, front := {
      name, types := [.action], subtypes := .attack :: (if arrow then [.arrow] else [])
      cost := some { actionPoints := 1 }, pitch := some 3, color := some .blue
      power := some 3, defense := some 3, keywords := [.goAgain] } }

private def first := fixture "Longdraw First"
private def second := fixture "Longdraw Second"
private def arrow := fixture "Longdraw Arrow" true
private def top := fixture "Longdraw Deck Top"
private def bow : CardDef := {
  id := ⟨"Longdraw Bow"⟩,
  front := { name := "Longdraw Bow", types := [.weapon], subtypes := [.bow] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MST.MST_232, first, second, arrow, top, bow]⟩
    active := some payer, turn := 3, phase := .actionPhase, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (fromArsenal : Bool) : Option Bool := do
  let (s, gloves) ← placeCard board payer .arms MST.MST_232
  let (s, _) ← placeCard s payer .weapon bow
  let (s, topId) ← placeCard s payer .deck top
  let (s, firstId) ← placeInHand s payer first
  let activate := act (.activateAbility gloves 0 none)
  let offersWithOne := (legalActions s).contains activate
  let (s, secondId) ← placeCard s payer (if fromArsenal then .arsenal else .hand) second
  let s := if fromArsenal then updateSingleObject s secondId (fun object => { object with faceDown := true }) else s
  let announcing ← runActions s [activate]
  let .chooseShuffleCards chooser 2 candidates [] false _ :: _ := announcing.pending | none
  let picking ← runActions announcing [act (.pickShuffleCard (some secondId))]
  let earlyConfirm := (legalActions picking).contains (act (.pickShuffleCard none))
  let picked ← runActions picking [act (.pickShuffleCard (some firstId))]
  let paid ← runActions picked [act (.pickShuffleCard none)]
  let resolved ← runActions paid passBoth
  let deck := paid.zone (.player payer .deck)
  let (resolved, arrowId) ← placeCard resolved payer .arsenal arrow
  let played ← runActions resolved [act (.playCard arrowId)]
  let attacked ← runActions played (passBoth ++ passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return MST.MST_232.wfBool && MST.MST_232.front.keywords.contains .battleworn &&
    !offersWithOne && chooser == payer && candidates.length == 2 && candidates.contains firstId && candidates.contains secondId &&
    !earlyConfirm && !((legalActions picking).contains (act (.pickShuffleCard (some secondId)))) &&
    (picking.zone (.player payer .arms)).contains gloves &&
    (paid.zone (.player payer .arms)).isEmpty && (paid.zone (.player payer .graveyard)).length == 1 &&
    deck.head? == some topId && (deck.filterMap paid.cardDefOf?).map CardDef.id == [top.id, second.id, first.id] &&
    linkAttackPower attacked link == 7

#guard scenario false == some true
#guard scenario true == some true

end FabTest.LongdrawHalfGlove
