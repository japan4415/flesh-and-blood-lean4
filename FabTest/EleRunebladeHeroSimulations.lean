module

import FabTest.CruSimulationFixtures
import FabCards.ELE
meta import FabTest.CruSimulationFixtures
meta import FabCards.ELE

/-! # Tales of Aria Runeblade hero triggers -/

namespace FabTest.EleRunebladeHeroSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) (life : Int) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer life).setLife opponent 30).setPool payer { actionPoints := 6 }

private def pay (state : GameState) (id : ObjId) : Option GameState :=
  runActions state [⟨.player payer, .playCard id⟩]

private def token (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.token], subtypes := [.aura] } }

private def tokensOf (state : GameState) (definition : CardDef) : Nat :=
  (state.zone (.player payer .permanent)).countP fun id => (state.cardDefOf? id).any (·.id == definition.id)

private def resolveEmbodiment (state : GameState) (hero : ObjId) : Option GameState := do
  if state.pendingTriggers.isEmpty then return state else
    let [waiting] ← some state.pendingTriggers | none
    if waiting.source != hero then none else
    runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger waiting.id⟩]
      ++ passBoth)

-- ELE062–ELE063 follow the official erratum. Only the first qualifying
-- hit or arcane-damage event this turn creates Earth. The second paid
-- non-attack action creates Lightning before its own effect resolves.
private def briar (adult arcaneFirst : Bool) : Option Bool := do
  let life := if adult then 40 else 20
  let hero := if adult then FabCards.ELE.ELE_062 else FabCards.ELE.ELE_063
  let earth := { token "Test Earth defensive embodiment" with id := FabCards.ELE.ELE_109.id }
  let lightning := { token "Test Lightning offensive embodiment" with id := FabCards.ELE.ELE_110.id }
  let action : CardDef :=
    { id := ⟨"simulation-embodiment-non-attack"⟩
      front := { name := "Test unrelated arcane damage action", types := [.action], keywords := [.goAgain],
                 cost := some { actionPoints := 1 },
                 playEffect := some { body := .prim (.dealDamage .arcane (.seated opponent) (.const 1)) } } }
  let attack : CardDef :=
    { id := ⟨"simulation-embodiment-attack-card"⟩
      front := { name := "Test damage-source attack card", types := [.action], subtypes := [.attack],
                 cost := some { actionPoints := 1 }, power := some 2 } }
  let blocker : CardDef :=
    { id := ⟨"simulation-embodiment-full-block"⟩
      front := { name := "Test full block", types := [.action], defense := some 4 } }
  let cards := [hero, earth, lightning, action, attack, blocker]
  let (withHero, heroId) ← placeCard (board cards life) payer .hero hero
  let (withFirst, a) ← placeInHand withHero payer action
  let (withSecond, b) ← placeInHand withFirst payer action
  let (withThird, c) ← placeInHand withSecond payer action
  let (withStart, first) ← placeInHand withThird payer attack
  let (withNext, second) ← placeInHand withStart payer attack
  let (withLast, third) ← placeInHand withNext payer attack
  let (withAfter, tomorrow) ← placeInHand withLast payer attack
  let (ready, wall) ← placeInHand withAfter opponent blocker
  let utility (state : GameState) (id : ObjId) : Option GameState := do
    let paid ← pay state id
    let staged ← resolveEmbodiment paid heroId
    runActions staged passBoth
  let n1 ← utility ready a
  let n2 ← utility n1 b
  let n3 ← utility n2 c
  let combat (state : GameState) (id : ObjId) (isBlocked effectDamage : Bool) :
      Option (GameState × Nat) := do
    let paid ← pay state id
    let current ← runActions paid passBoth
    let live ← (current.combat.bind CombatChain.activeLink?).bind (·.attack)
    let arcane := Frame.run payer live false [] [.prim (.dealDamage .arcane (.seated opponent) (.const 1))]
    let (charged, _) ← if effectDamage then
        (advance 64 { current with pending := arcane :: .flushTriggers :: current.pending } []).toOption
      else some (current, [])
    let recorded ← resolveEmbodiment charged heroId
    let blocks := if isBlocked then [Action.mk (.player opponent) (.defendCard wall)] else []
    let hit ← runActions recorded
      (passBoth ++ blocks ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
    let queued ← resolveEmbodiment hit heroId
    let closed ← runActions queued (passBoth ++ passBoth)
    return (closed, tokensOf recorded earth)
  let (blocked, beforePhysical) ← combat n3 first true arcaneFirst
  let (hit, _) ← combat blocked second false false
  let (sameTurn, _) ← combat hit third false true
  let cleanup := { sameTurn with pending := [.endTurnCleanup payer] }
  let (cleaned, _) ← (advance 64 cleanup []).toOption
  let next := { cleaned with turn := cleaned.turn + 1, phase := .actionPhase, pending := [.priority payer 0] }
  let (newDamage, _) ← combat (next.setPool payer { actionPoints := 1 }) tomorrow false false
  return tokensOf n1 lightning == 0 && tokensOf n2 lightning == 1 && tokensOf n3 lightning == 1 &&
    (n3.nonAttackActionsThisTurn.count payer == 3) && tokensOf n3 earth == 0 &&
    beforePhysical == (if arcaneFirst then 1 else 0) && tokensOf blocked earth == beforePhysical &&
    tokensOf hit earth == 1 && tokensOf sameTurn earth == 1 && tokensOf newDamage earth == 2 &&
    (newDamage.zone (.player opponent .permanent)).isEmpty &&
    newDamage.lifeOf payer == life && newDamage.lifeOf opponent == (if arcaneFirst then 19 else 20)

#guard [true, false].all fun adult => [true, false].all fun arcane =>
  briar adult arcane == some true

end FabTest.EleRunebladeHeroSimulations
