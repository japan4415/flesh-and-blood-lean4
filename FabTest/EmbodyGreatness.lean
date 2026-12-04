module

import FabCards.PEN
import FabCards.CRU
import FabCards.EVR
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.CRU
meta import FabCards.EVR
meta import FabTest.CruSimulationFixtures

namespace FabTest.EmbodyGreatness

open Fab FabCards FabTest.CruSimulationFixtures

private def embody := PEN.PEN_121_Y
private def shiyana := CRU.CRU_097
private def kano := ARC.ARC_113
private def youngKano := ARC.ARC_114
private def bravo := WTR.WTR_038
private def star := EVR.EVR_017

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def scenario (configured : Bool) : Option Bool := do
  let config := if configured then GameConfig.ccDuel
      (banList := { livingLegendHeroes := [bravo.front.name, youngKano.front.name] })
    else .ccDuel
  let initial : GameState := {
    config, cards := ⟨[embody, shiyana, kano, youngKano, bravo, star]⟩,
    active := some payer, turn := 3, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := (initial.setLife payer 17).setLife opponent 30
  let (s, hero) ← placeCard s payer .hero shiyana
  let (s, hand) ← placeInHand s payer embody
  let choosing ← runActions s (act (.playCard hand) :: passBoth)
  let .chooseModal _ _ _ _ choices _ :: _ := choosing.pending | none
  let available := choices.filterMap fun
    | .prim (.transform (.becomeLivingLegendHero _ selected)) => selected
    | _ => none
  let destination := if configured then bravo else kano
  let selected ← available.idxOf? destination.id
  let (done, events) ← (step 64 choosing (act (.pickMode selected))).toOption
  let opponentTurn := ({ done with active := some opponent }).startTurnEffects
  let nextOwnTurn := ({ opponentTurn with active := some payer }).startTurnEffects
  return embody.wfBool &&
    available.length == (if configured then 1 else 2) &&
    !available.contains youngKano.id &&
    (if configured then !available.contains kano.id else !available.contains bravo.id && available.contains star.id) &&
    events.contains (.namedCard payer destination.front.name) &&
    (done.characteristics hero).any (fun face => face.name == destination.front.name && face.life == shiyana.front.life) &&
    (opponentTurn.characteristics hero).any (·.name == destination.front.name) &&
    (nextOwnTurn.characteristics hero).any (·.name == shiyana.front.name) &&
    (done.lifeOf payer == (17 : Int)) && (nextOwnTurn.lifeOf payer == (17 : Int))

#guard scenario false == some true
#guard scenario true == some true

end FabTest.EmbodyGreatness
