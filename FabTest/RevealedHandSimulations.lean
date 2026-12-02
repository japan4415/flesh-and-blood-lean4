module

import FabCards.UPR
import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.RevealedHandSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.UPR FabCards.OUT FabCards.DYN

private def handCard (name : String) (type : CardType) (cost : Nat) (color : ColorStrip) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, types := [type], color := some color, pitch := some 1, defense := some 3
        cost := some { actionPoints := if type == .action then 1 else 0, resources := cost } } }

private def ice : CardDef :=
  let card := handCard "Revealed hand test ice" .action 0 .blue
  { card with front := { card.front with supertypes := [.talent .ice] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 4, active := some payer,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let full := ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 8 }
  full.setPool opponent { actionPoints := 1, resources := 8 }

private def selectCard (p : PlayerId) (card : Option ObjId) : Action :=
  ⟨.player p, .pickShuffleCard card⟩

private def brainScenario (spell : CardDef) (maximum : Nat) (fused haveMatch : Bool) : Option Bool := do
  let eligible := handCard "Brain Freeze test eligible action" .action maximum .red
  let expensive := handCard "Brain Freeze test expensive action" .action (maximum + 1) .yellow
  let instant := handCard "Brain Freeze test instant" .instant 0 .blue
  let (s, spellId) ← placeInHand (board [spell, ice, eligible, expensive, instant]) payer spell
  let (s, reveal) ← placeInHand s payer ice
  let (s, other) ← placeInHand s opponent expensive
  let (s, wrongType) ← placeInHand s opponent instant
  let (s, chosen) ← if haveMatch then placeInHand s opponent eligible else some (s, other)
  let (s, oldTop) ← placeCard s opponent .deck expensive
  let declaration ← runActions s [⟨.player payer, .playCard spellId⟩]
  let casting ← runActions declaration [⟨.player payer, .pickHeroTarget opponent⟩, ⟨.player payer, .pickMay fused⟩]
  let paid ← if fused then
    runActions casting [⟨.player payer, .pickHandCostCard reveal⟩] else some casting
  let ready ← runActions paid [⟨.player payer, .pass⟩]
  let (opened, events) ← (step 64 ready ⟨.player opponent, .pass⟩).toOption
  let publicCards := events.filterMap fun
    | .revealed who id _ => if who == opponent then some id else none
    | _ => none
  let mustSelect := fused && haveMatch
  let options := legalActions opened
  let result ← if mustSelect then runActions opened [selectCard payer (some chosen), selectCard payer none]
    else some opened
  let deck := result.zone (.player opponent .deck)
  return !(legalActions declaration).contains ⟨.player payer, .pickHeroTarget payer⟩ &&
    publicCards == s.zone (.player opponent .hand) &&
    !options.contains (selectCard payer none) && !options.contains (selectCard payer (some wrongType)) &&
    !options.contains (selectCard payer (some other)) &&
    options.contains (selectCard payer (some chosen)) == mustSelect &&
    (result.locate chosen).isNone == mustSelect &&
    (if mustSelect then deck.length == 2 && (deck.head?.bind result.cardDefOf?).any (·.id == eligible.id)
     else deck == [oldTop])

#guard [(UPR_116_R, 2), (UPR_117_Y, 1), (UPR_118_B, 0)].all fun (spell, cost) =>
  [false, true].all fun fused => [false, true].all fun matching =>
    brainScenario spell cost fused matching == some true

private def shakeScenario (reacted : Bool) (mode : Nat) : Option Bool := do
  let reaction := handCard "Shake Down test attack reaction" .attackReaction 0 .red
  let red := handCard "Shake Down test red card" .action 0 .red
  let blue := handCard "Shake Down test blue card" .action 0 .blue
  let (s, attack) ← placeInHand (board [OUT_013_R, reaction, red, blue]) payer OUT_013_R
  let (s, reacts) ← placeInHand s payer reaction
  let (s, redId) ← placeInHand s opponent red
  let (s, blueId) ← placeInHand s opponent blue
  let declared ← runActions s (⟨.player payer, .playCard attack⟩ :: passBoth ++ passBoth)
  let ready ← runActions declared (⟨.player opponent, .defendDone⟩ :: passBoth)
  let reactedState ← if reacted then runActions ready (⟨.player payer, .playCard reacts⟩ :: passBoth) else some ready
  let hit ← runActions reactedState passBoth
  if !reacted then return hit.pendingTriggers.isEmpty && hit.locate redId == some (.player opponent .hand)
  let triggered ← resolveSingleTrigger hit
  let (choice, events) ← (step 64 triggered ⟨.player payer, .pickMode mode⟩).toOption
  let [(chosen, expected)] := if mode == 0 then [(redId, red)] else if mode == 2 then [(blueId, blue)] else []
    | return events.contains (.revealed opponent redId red.id) &&
        events.contains (.revealed opponent blueId blue.id) && (choice.zone (.player opponent .banished)).isEmpty
  let done ← runActions choice [selectCard payer (some chosen), selectCard payer none]
  let other := if mode == 0 then blueId else redId
  let legal := legalActions choice
  return events.contains (.revealed opponent redId red.id) && events.contains (.revealed opponent blueId blue.id) &&
    legal.contains (selectCard payer (some chosen)) && !legal.contains (selectCard payer (some other)) &&
    !legal.contains (selectCard opponent (some chosen)) && (done.locate chosen).isNone &&
    ((done.zone (.player opponent .banished)).head?.bind done.cardDefOf?).any (·.id == expected.id)

#guard [false, true].all fun reacted => [0, 1, 2].all fun mode => shakeScenario reacted mode == some true

private def edictScenario (royal : Bool) : Option Bool := do
  let character : CardDef :=
    { id := ⟨"Imperial Edict test hero"⟩
      front :=
        { name := "Imperial Edict test hero", types := [.hero], life := some 30
          supertypes := if royal then [.talent .royal] else [.generic] } }
  let victim := handCard "Imperial Edict named test card" .action 0 .red
  let other := handCard "Imperial Edict unnamed test card" .action 0 .blue
  let (s, _) ← placeCard (board [DYN_240_R, character, victim, other]) payer .hero character
  let (s, source) ← placeCard s payer .permanent DYN_240_R
  let (s, mine) ← placeInHand s payer victim
  let (s, theirs) ← placeInHand s opponent victim
  let (s, unbound) ← placeInHand s opponent other
  let prepared ← runActions s [⟨.player payer, .activateAbility source 0⟩, ⟨.player payer, .pass⟩]
  let (choosing, revealed) ← (step 64 prepared ⟨.player opponent, .pass⟩).toOption
  let mode ← (knownCardNames choosing).findIdx? (· == victim.front.name)
  let (settled, nomination) ← (step 64 choosing ⟨.player payer, .pickMode mode⟩).toOption
  let otherTurn := ({ settled with active := some opponent }).startTurnEffects
  let ownTurn := ({ otherTurn with active := some payer }).startTurnEffects
  return (settled.locate source).isNone && (settled.poolOf payer).actionPoints == 1 &&
    revealed.contains (.revealed opponent theirs victim.id) == royal &&
    revealed.contains (.revealed opponent unbound other.id) == royal &&
    !revealed.contains (.revealed payer mine victim.id) &&
    nomination.contains (.namedCard payer victim.front.name) &&
    !canPlayCard settled payer mine && !canPlayCard otherTurn opponent theirs &&
    canPlayCard otherTurn opponent unbound && canPitchCard otherTurn opponent theirs &&
    canPlayCard ownTurn payer mine

#guard [false, true].all fun royal => edictScenario royal == some true

end FabTest.RevealedHandSimulations
