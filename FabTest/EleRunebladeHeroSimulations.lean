module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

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

private def execute (state : GameState) (actions : List Action) :
    Option (GameState × List Event) :=
  actions.foldlM (fun (state, events) action => do
    let (next, more) ← (step 64 state action).toOption
    some (next, events ++ more)) (state, [])

private def token (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.token], subtypes := [.aura] } }

private def tokensOf (state : GameState) (definition : CardDef) : Nat :=
  (state.zone (.player payer .permanent)).countP fun id => (state.cardDefOf? id).any (·.id == definition.id)

private def triggerToken (state : GameState) (hero : ObjId) (token : CardDef) (index : Nat) (once : Bool) :
    Option GameState := do
  let trigger : PendingTrigger :=
    { id := 0, source := hero, controller := payer, abilityIdx := index
      sourceLki := captureLki state hero payer, effect := .prim (.createToken .controller token.id 1) }
  let queued := queueCardTriggers state [(trigger, once)]
  if queued.pendingTriggers.isEmpty then return queued else
    let (starting, _) ← (advance 64 { queued with pending := .flushTriggers :: queued.pending } []).toOption
    let [waiting] ← some starting.pendingTriggers | none
    runActions starting ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger waiting.id⟩]
      ++ passBoth)

-- ELE062–ELE063 follow the official erratum. Only the first qualifying
-- hit or arcane-damage event this turn creates Earth. The second paid
-- non-attack action creates Lightning before its own effect resolves.
private def briar (adult arcaneFirst : Bool) : Option Bool := do
  let life := if adult then 40 else 20
  let hero : CardDef :=
    { id := ⟨"simulation-runeblade-embodiment-hero"⟩
      front := { name := "Test Runeblade dual-talent hero", types := [.hero],
                 subtypes := if adult then [] else [.young], life := some life, intellect := some 4,
                 keywords := [.essence [.talent .earth, .talent .lightning]] } }
  let earth := token "Test Earth defensive embodiment"
  let lightning := token "Test Lightning offensive embodiment"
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
  let registerDamage (state : GameState) (face : CardFace) (events : List Event) : Option GameState := do
    let eligible := face.hasType .action && face.hasSubtype .attack && events.any fun
      | .damageDealt target _ amount => target == opponent && amount > 0
      | _ => false
    if eligible then triggerToken state heroId earth 0 true else some state
  let utility (state : GameState) (id : ObjId) : Option GameState := do
    let paid ← pay state id
    let staged ← if paid.nonAttackActionsThisTurn.count payer == 2 then
        triggerToken paid heroId lightning 1 false
      else some paid
    let (resolved, events) ← execute staged passBoth
    registerDamage resolved action.front events
  let n1 ← utility ready a
  let n2 ← utility n1 b
  let n3 ← utility n2 c
  let combat (state : GameState) (id : ObjId) (isBlocked effectDamage : Bool) :
      Option (GameState × Nat) := do
    let paid ← pay state id
    let current ← runActions paid passBoth
    let live ← (current.combat.bind CombatChain.activeLink?).bind (·.attack)
    let arcane := Frame.run payer live false [] [.prim (.dealDamage .arcane (.seated opponent) (.const 1))]
    let (charged, events) ← if effectDamage then (advance 64 { current with pending := arcane :: current.pending } []).toOption
      else some (current, [])
    let recorded ← registerDamage charged attack.front events
    let blocks := if isBlocked then [Action.mk (.player opponent) (.defendCard wall)] else []
    let (hit, combatEvents) ← execute recorded
      (passBoth ++ blocks ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
    let queued ← registerDamage hit attack.front combatEvents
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
