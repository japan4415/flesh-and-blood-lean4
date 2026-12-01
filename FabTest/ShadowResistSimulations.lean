module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.ShadowResistSimulations

open Fab FabTest.CruSimulationFixtures

private def shadowHero : CardDef :=
  { id := ⟨"resist-shadow-hero-fixture"⟩,
    front := { name := "Shadow hero fixture", types := [.hero], supertypes := [.talent .shadow] } }

private def ordinaryHero : CardDef :=
  { id := ⟨"resist-generic-hero-fixture"⟩,
    front := { name := "Ordinary hero fixture", types := [.hero] } }

private def ordinaryAttack := FabCards.WTR.WTR_203_R

private def shadowAttack : CardDef :=
  { ordinaryAttack with
    id := ⟨"resist-shadow-attack-fixture"⟩
    front := { ordinaryAttack.front with supertypes := [.talent .shadow] } }

private def board (equipment : CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel,
      cards := ⟨[equipment, ordinaryAttack, shadowAttack, ordinaryHero, shadowHero]⟩,
      active := some payer, turn := 6, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 21).setLife opponent 25).setPool payer { resources := 3, actionPoints := 1 }

private def payResist? (s : GameState) : Option Action :=
  (legalActions s).find? fun act =>
    act.actor == .player opponent && match act.kind with
      | .pickReplacement (some _) => true
      | _ => false

private def testDamage (equipment : CardDef) (zone : ZoneKind) (shadow : Bool) (kind : DamageKind) :
    Option Bool := do
  let (s, _) ← placeCard (board equipment) payer .hero (if shadow then shadowHero else ordinaryHero)
  let (s, source) ← placeCard s opponent zone equipment
  let payload := if kind == .physical then do
      let card := if shadow then ordinaryAttack else shadowAttack
      let (ready, attack) ← placeInHand s payer card
      let recipient := if zone == .permanent then [⟨.player payer, .pickHeroTarget opponent⟩] else []
      let defending ← runActions ready ([⟨.player payer, .playCard attack⟩] ++ recipient ++ passBoth ++ passBoth)
      runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
    else
      ((advance 64 { s with pending := [.run payer ⟨0⟩ false []
        [.prim (.dealDamage kind (.seated opponent) (.const 4))]] } []).toOption).map Prod.fst
  let waiting ← payload
  if !shadow then return (payResist? waiting).isNone && waiting.lifeOf opponent == 21 &&
    waiting.locate source == some (.player opponent zone)
  let accept ← payResist? waiting
  let (paid, events) ← (step 64 waiting accept).toOption
  let declined ← runActions waiting [⟨.player opponent, .pickReplacement none⟩]
  return waiting.lifeOf opponent == 25 && paid.lifeOf opponent == 22 && declined.lifeOf opponent == 21 &&
    events.contains (.destroyed source) && (paid.locate source).isNone &&
    declined.locate source == some (.player opponent zone)

#guard [(.head, FabCards.IAR.IAR_224), (.chest, FabCards.IAR.IAR_225),
  (.arms, FabCards.IAR.IAR_226), (.legs, FabCards.IAR.IAR_227), (.permanent, FabCards.IAR.IAR_088_R)].all
  fun (zone, source) => [DamageKind.physical, DamageKind.arcane].all fun kind =>
    testDamage source zone true kind == some true && testDamage source zone false kind == some true

end FabTest.ShadowResistSimulations
