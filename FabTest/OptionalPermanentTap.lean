module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.OptionalPermanentTap

open Fab FabCards FabTest.CruSimulationFixtures

private def cargo := SEA.SEA_042
private def plain := WTR.WTR_203_R
private def crew : CardDef :=
  { id := ⟨"Fixture crew"⟩
    front := { name := "Fixture ally", types := [.token], subtypes := [.ally], power := some 1, life := some 1 } }
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (card : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[plain, card, cargo, crew]⟩, turn := 6, phase := .actionPhase,
    active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 2, resources := 9 }

private def placeToken (s : GameState) (p : PlayerId) (card : CardDef) (tapped : Bool := false) :
    Option (GameState × ObjId) :=
  addObject s (.player p .permanent)
    { kind := .token card.id, owner := p, controller := p, timestamp := ⟨0⟩, tapped, life := card.front.life } .top

private def attack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, hand) ← placeInHand s payer card
  let announced ← runActions s [act (.playCard hand)]
  let declared ← match announced.pending with
    | .chooseAttackRecipient _ _ _ :: _ => runActions announced [act (.pickHeroTarget opponent)]
    | _ => some announced
  runActions declared passBoth

private def shipHit (card : CardDef) (makeCog accept : Bool) : Option Bool := do
  let (s, id) ← placeToken (board card) payer cargo
  let attacking ← attack s card
  let defending ← runActions attacking passBoth
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let choosing ← resolveSingleTrigger hit
  let result ← runActions choosing (act (.pickMode (if accept then 1 else 0)) ::
    (if accept then [act (.pickMode 0)] else []))
  return (result.obj? id).any (fun object => object.tapped == accept &&
      object.counterCount .steam == (if accept && !makeCog then 1 else 0)) &&
    controlledPermanentCount result payer cargo.id == (if accept && makeCog then 2 else 1)

#guard [true, false].all fun accept =>
  [SEA.SEA_015_R, SEA.SEA_016_Y, SEA.SEA_017_B].all (fun card => shipHit card false accept == some true) &&
  [SEA.SEA_018_R, SEA.SEA_019_Y, SEA.SEA_020_B].all (fun card => shipHit card true accept == some true)

private def shipActivations (card : CardDef) : Option Bool := do
  let (s, first) ← placeToken (board card) payer cargo
  let (s, second) ← placeToken s payer cargo
  let (s, third) ← placeToken s payer cargo
  let initial ← attack s card
  let link ← initial.combat.bind CombatChain.activeLink?
  let id ← link.attack
  let choices := [act (.activateAbility id 1 (some first)), act (.activateAbility id 1 (some second))]
  let settled ← runActions initial (choices.flatMap fun action => action :: passBoth)
  let result ← settled.combat.bind CombatChain.activeLink?
  return linkAttackPower settled result == linkAttackPower initial link + 2 &&
    (settled.obj? first).any (·.tapped) && (settled.obj? second).any (·.tapped) &&
    (settled.obj? third).any (!·.tapped) &&
    !(availableActivations settled payer).contains (id, 1, some third, none)

#guard [SEA.SEA_015_R, SEA.SEA_016_Y, SEA.SEA_017_B, SEA.SEA_018_R, SEA.SEA_019_Y, SEA.SEA_020_B].all
  fun card => shipActivations card == some true

private def attackCrew (card : CardDef) (keyword : KeywordInst) (accept tapped : Bool) : Option Bool := do
  let (s, id) ← placeToken (board card) payer crew tapped
  let (s, enemy) ← placeToken s opponent crew
  let (s, cog) ← placeToken s payer cargo
  let declared ← attack s card
  let choosing ← resolveSingleTrigger declared
  let finished ← if tapped then some choosing else runActions choosing [act (.pickMode (if accept then 1 else 0))]
  let link ← finished.combat.bind CombatChain.activeLink?
  return linkHasKeyword finished link keyword == (accept && !tapped) &&
    (finished.obj? id).any (·.tapped == (accept || tapped)) &&
    (finished.obj? enemy).any (!·.tapped) && (finished.obj? cog).any (!·.tapped)

#guard [true, false].all fun accept => [true, false].all fun tapped =>
  attackCrew SEA.SEA_053_R .overpower accept tapped == some true &&
  attackCrew SEA.SEA_054_R .goAgain accept tapped == some true

private def defendingCost (card payment : CardDef) (createCargo accept : Bool) : Option Bool := do
  let (s, token) ← placeToken (board card) opponent payment
  let (s, id) ← placeInHand s opponent card
  let attacking ← attack s plain
  let defending ← runActions attacking passBoth
  let blocked ← runActions defending [defend (.defendCard id), defend .defendDone]
  let choosing ← resolveSingleTrigger blocked
  let finished ← runActions choosing (defend (.pickMode (if accept then 1 else 0)) ::
    (if accept && createCargo then [defend (.pickMode 0)] else []))
  let link ← finished.combat.bind CombatChain.activeLink?
  let [blocker] := link.defending | none
  return (finished.obj? token).any (·.tapped == accept) &&
    cardDefenseOnLink finished link blocker == card.front.defense.getD 0 + (if accept && !createCargo then 1 else 0) &&
    controlledPermanentCount finished opponent cargo.id == (if createCargo && accept then 2 else if createCargo then 1 else 0)

#guard [true, false].all fun accept =>
  defendingCost SEA.SEA_023_B cargo true accept == some true &&
  defendingCost SEA.SEA_055_R crew false accept == some true

end FabTest.OptionalPermanentTap
