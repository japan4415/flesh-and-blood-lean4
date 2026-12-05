module

import FabCards.DTD
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.LightSoul

open Fab FabCards FabTest.CruSimulationFixtures

private def red := WTR.WTR_203_R
private def yellow := WTR.WTR_204_Y
private def lightOfSol := DTD.DTD_000_Y
private def strike : CardDef :=
  { id := ⟨"fixture-light-soul-strike"⟩
    front := {
      name := "Fixture light soul strike", types := [.action], subtypes := [.attack]
      cost := some { actionPoints := 1, resources := 2 }, keywords := [.goAgain]
      power := some 5, defense := some 3 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [strike, red, yellow, lightOfSol]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def pitchGem (top : CardDef) (accept : Bool) : Option Bool := do
  let (s, revealed) ← placeCard (board []) payer .deck top
  let (s, gem) ← placeInHand s payer lightOfSol
  let (s, attack) ← placeInHand s payer strike
  let announced ← runActions s [act (.playCard attack), act (.pitchCard gem)]
  let offered ← resolveSingleTrigger announced
  let isYellow := top.front.color == some .yellow
  let resolved ← if isYellow then runActions offered [act (.pickMay accept)] else some offered
  let moved := isYellow && accept
  let soul := resolved.zone (.player payer .soul)
  return lightOfSol.front.wfBool && !resolved.chargedThisTurn.contains payer &&
    resolved.cardsEnteredSoulThisTurn.contains payer == moved &&
    (resolved.zone (.player payer .deck)) == (if moved then [] else [revealed]) &&
    soul.length == (if moved then 1 else 0) &&
    soul.all (fun id => (resolved.cardDefOf? id).any (·.id == top.id))

#guard pitchGem yellow true == some true && pitchGem yellow false == some true && pitchGem red true == some true

private def soulBond (attack top : CardDef) : Option Bool := do
  let (s, revealed) ← placeCard ((board [attack]).setPool payer { actionPoints := 1, resources := 8 }) payer .deck top
  let (s, held) ← placeInHand s payer attack
  let announced ← runActions s (act (.playCard held) :: passBoth)
  let resolved ← resolveSingleTrigger announced
  let link ← resolved.combat.bind CombatChain.activeLink?
  let moved := top.front.color == some .yellow
  return attack.front.wfBool && linkAttackPower resolved link == (attack.front.power.getD 0).toNat + (if moved then 1 else 0) &&
    (resolved.zone (.player payer .soul)).length == (if moved then 1 else 0) &&
    resolved.cardsEnteredSoulThisTurn.contains payer == moved && !resolved.chargedThisTurn.contains payer &&
    (resolved.zone (.player payer .deck)) == (if moved then [] else [revealed])

#guard [PEN.PEN_186_R, PEN.PEN_187_Y, PEN.PEN_188_B].all fun card =>
  soulBond card yellow == some true && soulBond card red == some true

private def chargeBanneret (s : GameState) (player : PlayerId) (banneret : CardDef) : Option GameState := do
  let (ready, source) ← placeInHand s player banneret
  let .priority actPlayer passes :: rest := ready.pending | none
  let staged := { ready with pending :=
    [.run player source false [] [.prim (.charge (.seated player))], .flushTriggers, .priority actPlayer passes] ++ rest }
  let (queued, _) ← (advance 64 staged []).toOption
  resolveSingleTrigger queued

private def hitReward (card : CardDef) (life : Bool) : Option Bool := do
  let s := (board [card]).setPool payer { actionPoints := 4, resources := 8 }
  let (s, first) ← placeInHand s payer strike
  let (s, second) ← placeInHand s payer strike
  -- Keep the Banneret on top of hand so the single charge moves it.
  let charged ← chargeBanneret s payer card
  let opened ← runActions charged (act (.playCard first) :: passBoth ++ passBoth)
  let damage ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  let rewarded ← resolveSingleTrigger damage
  let continued ← runActions rewarded passBoth
  let next ← runActions continued (act (.playCard second) :: passBoth ++ passBoth)
  let again ← runActions next (other .defendDone :: passBoth ++ passBoth)
  return card.front.wfBool && rewarded.delayedTriggers.isEmpty && again.pendingTriggers.isEmpty &&
    rewarded.lifeOf payer == (if life then 31 else 30) &&
    (rewarded.poolOf payer).resources == (if life then 6 else 7)

#guard hitReward DTD.DTD_055_Y true == some true && hitReward DTD.DTD_056_Y false == some true

private def nextDefense : Option Bool := do
  let resilience := DTD.DTD_054_Y
  let (s, defense) ← placeInHand ((board [resilience]).setPool payer { actionPoints := 1, resources := 5 }) opponent strike
  let (s, incoming) ← placeInHand s payer strike
  let shielded ← chargeBanneret s opponent resilience
  let defending ← runActions shielded (act (.playCard incoming) :: passBoth ++ passBoth)
  let blocked ← runActions defending [other (.defendCard defense)]
  let link ← blocked.combat.bind CombatChain.activeLink?
  return resilience.front.wfBool && linkTotalDefense blocked link == 4

#guard nextDefense == some true

end FabTest.LightSoul
