module

import FabCards.SEA
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.UntapAndToughnessSimulations

open Fab FabTest.CruSimulationFixtures

private def cog := FabCards.SEA.SEA_042
private def attackCard := FabCards.WTR.WTR_203_R
private def hero := FabCards.WTR.Meta.WTR_002_meta

private def fixtureWeapon (name : String) (subtype : Subtype) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.weapon], subtypes := [subtype] } }

private def gun := fixtureWeapon "untap-test-gun" .gun
private def bow := fixtureWeapon "untap-test-bow" .bow

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[cog, attackCard, hero, gun, bow] ++ cards⟩,
      active := some payer, turn := 6, phase := .actionPhase, turnOrder := [payer, opponent],
      pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 31).setPool payer { resources := 12, actionPoints := 4 }

private def tap (s : GameState) (id : ObjId) : GameState :=
  updateSingleObject s id (fun obj => { obj with tapped := true })

private def tapped (s : GameState) (id : ObjId) : Bool :=
  (s.obj? id).any (·.tapped)

private def choice (s : GameState) (wanted : ObjId) : Option Action := do
  let .chooseModal _ _ _ _ options _ :: _ := s.pending | none
  let idx ← options.findIdx? fun
    | .prim (.untapSelected _ _ id _) => id == wanted
    | _ => false
  return ⟨.player payer, .pickMode idx⟩

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def lubricate : Option Bool := do
  let card := FabCards.SEA.SEA_022_B
  let ready := createTokens (createTokens (board [card]) payer cog.id 4) opponent cog.id 1
  let [one, two, three, four] := ready.zone (.player payer .permanent) | none
  let [rival] := ready.zone (.player opponent .permanent) | none
  let (s, spell) ← placeInHand ([one, two, three, four, rival].foldl tap ready) payer card
  let first ← runActions s (play spell :: passBoth)
  let a ← choice first two
  let second ← runActions first [a]
  let b ← choice second four
  let third ← runActions second [b]
  let c ← choice third one
  let (done, events) ← (step 64 third c).toOption
  let stopped ← runActions second [⟨.player payer, .pickMode 0⟩]
  return (choice first rival).isNone && (choice second two).isNone &&
    !tapped done one && !tapped done two && tapped done three && !tapped done four && tapped done rival &&
    events.contains (.untapped payer one) && tapped stopped four && !tapped stopped two

#guard lubricate == some true

private def unicycle : Option Bool := do
  let card := FabCards.SEA.SEA_010
  let initial := createTokens (board [card]) payer cog.id 1
  let [target] := initial.zone (.player payer .permanent) | none
  let (s, id) ← placeCard (tap initial target) payer .legs card
  let paid ← runActions s [⟨.player payer, .activateAbility id 0⟩]
  let done ← runActions paid passBoth
  return (done.locate id).isNone && !tapped done target &&
    (done.poolOf payer).actionPoints == 4

#guard unicycle == some true

private def selectedPreparation (card permanent : CardDef) (zone : ZoneKind) (bonus : Nat) : Option Bool := do
  let (s, target) ← placeCard (board [card, permanent]) payer zone permanent
  let (s, rival) ← placeCard s opponent zone permanent
  let qualified := { attackCard with
    id := ⟨"untap-test-attack"⟩
    front := { attackCard.front with
      supertypes := [.class_ .mechanologist]
      subtypes := if card.id == FabCards.SEA.SEA_101_R.id then [.attack, .arrow] else [.attack] } }
  let s := { s with cards := ⟨qualified :: s.cards.cards⟩ }
  let firing := if card.id == FabCards.SEA.SEA_101_R.id then ZoneKind.arsenal else .hand
  let (s, attackId) ← placeCard (tap (tap s target) rival) payer firing qualified
  let (s, id) ← placeInHand s payer card
  let choosing ← runActions s (play id :: passBoth)
  let option ← choice choosing target
  let (ready, events) ← (step 64 choosing option).toOption
  let declined ← runActions choosing [⟨.player payer, .pickMode 0⟩]
  let next ← runActions ready (play attackId :: (passBoth ++ passBoth))
  let link ← next.combat.bind CombatChain.activeLink?
  return (choice choosing rival).isNone && !tapped ready target && tapped ready rival && tapped declined target &&
    events.contains (.untapped payer target) && linkAttackPower next link == (qualified.front.power.getD 0).toNat + bonus

#guard selectedPreparation FabCards.SEA.SEA_039_R gun .weapon 4 == some true
#guard selectedPreparation FabCards.SEA.SEA_041_R cog .permanent 4 == some true
#guard selectedPreparation FabCards.SEA.SEA_101_R bow .weapon 3 == some true

private def perk (accept : Bool) : Option Bool := do
  let card := FabCards.SEA.SEA_040_R
  let (s, yourHero) ← placeCard (board [card]) payer .hero hero
  let (s, theirHero) ← placeCard s opponent .hero hero
  let (s, source) ← placeInHand (tap (tap s yourHero) theirHero) payer card
  let deciding ← runActions s (play source :: passBoth)
  let after ← runActions deciding [⟨.player payer, .pickMay accept⟩]
  return tapped after yourHero == !accept && tapped after theirHero &&
    after.activeEffects.any (·.op == .addPower 4)

#guard [true, false].all fun yes => perk yes == some true

private def composure (hit : Bool) : Option Bool := do
  let card := FabCards.SEA.SEA_210_B
  let shield := { attackCard with
    id := ⟨"untap-test-defender"⟩
    front := { attackCard.front with defense := some 10 } }
  let (s, yourHero) ← placeCard (board [card, shield]) payer .hero hero
  let (s, block) ← placeInHand s opponent shield
  let (s, source) ← placeInHand (tap s yourHero) payer card
  let (s, attack) ← placeInHand s payer attackCard
  let active ← runActions s (play source :: passBoth)
  let onChain ← runActions active (play attack :: (passBoth ++ passBoth))
  let assigned ← if hit then some onChain else runActions onChain [⟨.player opponent, .defendCard block⟩]
  let resolved ← runActions assigned (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let result ← if hit then do
      let t ← resolved.pendingTriggers.head?
      runActions resolved ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger t.id⟩] ++ passBoth)
    else some resolved
  return tapped result yourHero == !hit

#guard [true, false].all fun hit => composure hit == some true

private def humbleEntrance : Option Bool := do
  let card := FabCards.SUP.SUP_060_B
  let token := FabCards.SUP.SUP_241
  let (s, source) ← placeInHand (board [card, token]) payer card
  let (s, defending) ← placeInHand s payer attackCard
  let (s, attack) ← placeInHand s opponent attackCard
  let made ← runActions s (play source :: passBoth)
  let (ownStart, _) ← (advance 64 { made with pending := [.startPhaseWork payer, .priority payer 0] } []).toOption
  let next := { made.setPool opponent { resources := 4 } with
    active := some opponent
    turn := made.turn + 1
    pending := [.startPhaseWork opponent, .actionPhaseStart opponent] }
  let (triggered, _) ← (advance 64 next []).toOption
  let choose := triggered.pendingTriggers.map (fun t => Action.mk (.player payer) (.pickTrigger t.id))
  let prepared ← runActions triggered (⟨.player opponent, .pickTriggerStart payer⟩ :: choose)
  let passes := [⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let defense ← runActions prepared (⟨.player opponent, .playCard attack⟩ :: (passes ++ passes))
  let defended ← runActions defense [⟨.player payer, .defendCard defending⟩]
  let link ← defended.combat.bind CombatChain.activeLink?
  return controlledPermanentCount made payer token.id == 3 && ownStart.pendingTriggers.isEmpty &&
    triggered.pendingTriggers.length == 3 && controlledPermanentCount prepared payer token.id == 0 &&
    linkTotalDefense defended link == (attackCard.front.defense.getD 0).toNat + 3

#guard humbleEntrance == some true

end FabTest.UntapAndToughnessSimulations
