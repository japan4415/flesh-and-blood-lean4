module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowCombatBanishSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def entry (name : String) (power : Option Int) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := if power.isSome then [.attack] else []
      cost := some { actionPoints := 1 }, power, defense := some 0 } }

private def large : CardDef := entry "Shadow combat fixture large" (some 7)
private def noPower : CardDef := entry "Shadow combat fixture non-attack" none
private def defender : CardDef := entry "Shadow combat fixture defender" (some 0)

private def board (source : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[source, large, noPower, defender]⟩, active := some payer, turn := 6
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 20 }

private def placed (s : GameState) (p : PlayerId) (card : CardDef) : Option (GameState × ObjId) := do
  let (s, id) ← placeInHand s p card
  moveObj s id .combatChain .top false

private def withEarlierLink (s : GameState) : Option (GameState × ObjId) := do
  let (s, attacker) ← placed s payer large
  let (s, blocker) ← placed s opponent defender
  let link : ChainLink := {
    linkId := ⟨1⟩, attacker := payer, defender := opponent, attack := some attacker
    attackLki := captureLki s attacker payer, defending := [blocker], hit := true }
  return ({ s with combat := some { step := .resolution, links := [link] } }, blocker)

private def selectTrigger (s : GameState) (player : PlayerId) (passes : List Action) :
    Option GameState := do
  let [trigger] := s.pendingTriggers | none
  let start := match s.pending.head? with
    | some (.chooseTriggerStart who) => [Action.mk (.player who) (.pickTriggerStart who)]
    | _ => []
  runActions s (start ++ [⟨.player player, .pickTrigger trigger.id⟩] ++ passes)

private def ingest (deckCard : CardDef) (bonus : Int) : Option Bool := do
  let card := IAR.IAR_007_Y
  let (s, top) ← placeCard (board card) payer .deck deckCard
  let (s, hand) ← placeInHand s payer card
  let attacking ← runActions s (⟨.player payer, .playCard hand⟩ :: passBoth)
  let state ← selectTrigger attacking payer passBoth
  let link ← state.combat.bind CombatChain.activeLink?
  let [banished] := state.zone (.player payer .banished) | none
  let power ← card.front.power
  return (state.cardDefOf? banished).any (·.id == deckCard.id) &&
    banished != top && (state.zone (.player payer .deck)).isEmpty &&
    linkAttackPower state link == clampNonNeg (power + bonus)

private def doomwake : Option Bool := do
  let card := IAR.IAR_006_R
  let (s, earlier) ← withEarlierLink (board card)
  let (s, hand) ← placeInHand s payer card
  let (s, blocker) ← placeInHand s opponent defender
  let defending ← runActions s (⟨.player payer, .playCard hand⟩ :: passBoth ++ passBoth)
  let damage ← runActions defending ([⟨.player opponent, .defendCard blocker⟩,
    ⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  let finished ← selectTrigger damage payer passBoth
  let [attack] := finished.zone (.player payer .banished) | none
  let [defended] := finished.zone (.player opponent .banished) | none
  return (finished.cardDefOf? attack).any (·.id == card.id) &&
    (finished.cardDefOf? defended).any (·.id == defender.id) &&
    (finished.zone .combatChain).contains earlier &&
    (finished.zone (.player opponent .graveyard)).isEmpty

private def reach (defended : Bool) : Option Bool := do
  let card := IAR.IAR_160
  let (s, priorDefender) ← withEarlierLink (board card)
  let (s, reach) ← placeCard s opponent .arms card
  let (s, currentAttack) ← placed s payer large
  let (s, currentBlocker) ← placed s opponent defender
  let (s, reach) ← if defended then moveObj s reach .combatChain .top false else some (s, reach)
  let chain ← s.combat
  let link : ChainLink := {
    linkId := ⟨2⟩, attacker := payer, defender := opponent, attack := some currentAttack
    attackLki := captureLki s currentAttack payer
    defending := currentBlocker :: (if defended then [reach] else []) }
  let s := { s with
    combat := some { chain with links := link :: chain.links }
    pending := [.combatStep .close currentAttack] }
  let (closure, _) ← (advance 64 s []).toOption
  let final ← if defended then selectTrigger closure opponent [] else some closure
  let banished := (final.zone (.player opponent .banished)).filterMap fun id =>
    (final.cardDefOf? id).map (·.id)
  return banished.length == (if defended then 3 else 0) &&
    banished.contains card.id == defended &&
    (final.zone (.player payer .banished)).isEmpty &&
    !(final.zone .combatChain).contains priorDefender

#guard ingest large 7 == some true
#guard ingest noPower 0 == some true
#guard doomwake == some true
#guard reach true == some true
#guard reach false == some true

end FabTest.ShadowCombatBanishSimulations
