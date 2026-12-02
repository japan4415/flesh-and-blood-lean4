module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.RosettaArcaneTargetingSimulations

open Fab FabCards FabCards.ROS FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"fixture-arcane-hero"⟩, front := { name := "Fixture hero", types := [.hero], life := some 30 } }

private def ally : CardDef :=
  { id := ⟨"fixture-arcane-ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 10 } }

private def amp : CardDef :=
  { id := ⟨"fixture-arcane-amp"⟩
    front := {
      name := "Fixture Amp", types := [.instant]
      playEffect := some { body := .prim (.amp .controller 1) } } }

private def breakAura : CardDef :=
  { id := ⟨"fixture-break-arcane-sigil"⟩
    front := {
      name := "Fixture destroy aura", types := [.instant]
      playEffect := some {
        body := .destroyPermanentChoice .controller { subtypes := [.aura] } false .nop .nop } } }

private def shield : CardDef := FabCards.MON.MON_104

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: ally :: amp :: breakAura :: shield :: cards⟩, active := some payer
    turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 5, resources := 12 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def play (s : GameState) (id : ObjId) (target : Option ObjId := none) : Option GameState :=
  runActions s (act (.playCard id) :: target.toList.map (act ∘ ActionKind.pickObjectTarget) ++ passBoth)

private def applyAmp (s : GameState) (boost : Bool) : Option GameState := do
  if !boost then return s
  let (s, id) ← placeInHand s payer amp
  play s id

private def setupTargets (s : GameState) : Option (GameState × ObjId × ObjId) := do
  let (s, _) ← placeCard s payer .hero hero
  let (s, rival) ← placeCard s opponent .hero hero
  let (s, friend) ← placeCard s opponent .permanent ally
  return (s, rival, friend)

private def damageTo (s : GameState) (targetHero : Bool) (friend : ObjId) : Int :=
  if targetHero then 30 - s.lifeOf opponent
  else 10 - ((livingPermanent? s friend).map Prod.snd).getD 0

private def aethertide (targetHero boost ward : Bool) : Option Bool := do
  let card := ROS_166_B
  let (s, rival, friend) ← setupTargets (board [card])
  let (s, arsenal) ← placeCard s opponent .arsenal amp
  let (s, casting) ← placeInHand s payer card
  let s ← applyAmp s boost
  let prepared := if ward then createTokens s opponent shield.id 1 else s
  let chosen := if targetHero then rival else friend
  let done ← play prepared casting (some chosen)
  let destroyed := targetHero && boost && !ward
  let expectedDamage := 1 + (if boost then 1 else 0) - (if targetHero && ward then 1 else 0)
  return damageTo done targetHero friend == expectedDamage &&
    (done.locate arsenal).isNone == destroyed &&
    (done.zone (.player opponent .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == amp.id)) == destroyed

#guard [false, true].all fun target => [false, true].all fun boost => [false, true].all fun ward =>
  aethertide target boost ward == some true

private def inferno (targetHero boost : Bool) : Option Bool := do
  let card := ROS_167_R
  let (s, rival, friend) ← setupTargets (board [card])
  let (s, casting) ← placeInHand s payer card
  let s ← applyAmp s boost
  let ready ← runActions s [act (.playCard casting), act (.pickObjectTarget (if targetHero then rival else friend))]
  let layer ← (ready.zone .stack).head?
  let once ← runActions ready passBoth
  let permit := if boost then do
      let [banished] := once.zone (.player payer .banished) | none
      let replay := act (.playCard banished)
      let twice ← play once banished (some rival)
      return banished != layer && !(once.obj? banished).any (·.faceDown) &&
        (legalActions once).contains replay && !(legalActions once).contains (act (.playCard banished true)) &&
        !(legalActions once.finishTurnEffects).contains replay &&
        twice.lifeOf opponent == once.lifeOf opponent - 4 &&
        (twice.zone (.player payer .banished)).isEmpty && (twice.poolOf payer).actionPoints == 3 &&
        (twice.poolOf payer).resources == 10
    else some ((once.zone (.player payer .banished)).isEmpty &&
      (once.zone (.player payer .graveyard)).any (fun id => (once.cardDefOf? id).any (·.id == card.id)))
  return damageTo once targetHero friend == (if boost then 5 else 4) && permit == some true

#guard [false, true].all fun target => [false, true].all fun boost => inferno target boost == some true

private def departSigil (s : GameState) (target : ObjId) : Option (GameState × List Event) := do
  let (s, breaker) ← placeInHand s payer breakAura
  let broken ← play s breaker
  let [trigger] := broken.pendingTriggers | none
  let choosing ← runActions broken [act (.pickTriggerStart payer)]
  let (stacked, events) ← (step 64 choosing (act (.pickTrigger trigger.id none (some target)))).toOption
  let done ← runActions stacked passBoth
  return (done, events)

private def sigil (targetHero ward : Bool) : Option Bool := do
  let card := ROS_168_B
  let (s, rival, friend) ← setupTargets (board [card])
  let (s, _) ← placeCard s payer .permanent card
  let prepared := if ward then createTokens s opponent shield.id 1 else s
  let chosen := if targetHero then rival else friend
  let (done, events) ← departSigil prepared chosen
  let dealt := !targetHero || !ward
  return damageTo done targetHero friend == (if dealt then 1 else 0) &&
    events.any (fun | .targetedLivingCard _ id => id == chosen | _ => false) &&
    (ampReplacements done payer).length == (if dealt then 1 else 0)

#guard [false, true].all fun target => [false, true].all fun ward => sigil target ward == some true

private def castChorus (card : CardDef) (amount : Nat) : Option Bool := do
  let (s, rival, friend) ← setupTargets (board [card])
  let (s, casting) ← placeInHand s payer card
  let hitHero ← play s casting (some rival)
  let hitAlly ← play s casting (some friend)
  return damageTo hitHero true friend == Int.ofNat amount && damageTo hitAlly false friend == Int.ofNat amount

private def discardChorus (card : CardDef) : Option Bool := do
  let damage := Effect.prim (.dealDamage .arcane .opposingHero (.const 1))
  let action := WTR.draftCard
    { id := ⟨"fixture-double-hit"⟩
      front := { name := "Fixture double hit", types := [.action], cost := some { actionPoints := 1 } } } []
    (some { body := .seqL [damage, damage] })
  let weapon := WTR.draftCard
    { id := ⟨"fixture-arcane-weapon"⟩, front := { name := "Fixture weapon", types := [.weapon] } }
    [.activated .instant false {} [] none false { body := damage }]
  let (s, rival, _) ← setupTargets (board [card, action, weapon, ROS_168_B])
  let (s, source) ← placeInHand s payer card
  let (s, spell) ← placeInHand s payer action
  let (s, armed) ← placeCard s payer .weapon weapon
  let (s, _) ← placeCard s payer .permanent ROS_168_B
  let empowered ← runActions s (act (.activateAbility source 0) :: passBoth)
  let unmodified ← runActions empowered (act (.activateAbility armed 0) :: passBoth)
  let doubled ← play unmodified spell
  let (withLki, _) ← departSigil doubled rival
  return unmodified.lifeOf opponent == 29 && doubled.lifeOf opponent == 25 &&
    withLki.lifeOf opponent == 23 && (ampReplacements withLki payer).length == 1

#guard [(ROS_170_R, 4), (ROS_171_Y, 3), (ROS_172_B, 2)].all fun (card, amount) =>
  castChorus card amount == some true && discardChorus card == some true

end FabTest.RosettaArcaneTargetingSimulations
