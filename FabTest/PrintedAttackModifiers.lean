module

import FabCards.DYN
import FabCards.EVR
import FabCards.HNT
import FabCards.IAR
import FabCards.MON
import FabCards.OUT
import FabCards.RVD
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.EVR
meta import FabCards.HNT
meta import FabCards.IAR
meta import FabCards.MON
meta import FabCards.OUT
meta import FabCards.RVD
meta import FabTest.CruSimulationFixtures

namespace FabTest.PrintedAttackModifiers

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let start : GameState :=
    { config := .ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((start.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 2 }

private def install (s : GameState) (card : CardDef) : Option GameState := do
  let (ready, id) ← placeInHand s payer card
  runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)

private def hit (attacking : GameState) : Option GameState :=
  runActions attacking (passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)

private def resolveHit (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def weapon (kind : Subtype) : CardDef :=
  { id := ⟨"review-weapon"⟩
    front := {
      name := "Test weapon"
      types := [.weapon]
      subtypes := [kind, .oneHanded]
      power := some 2
      abilities := [FabCards.WTR.weaponAttackAbility 1]
    } }

private def attackCard (power : Int) (affinity : List Supertype) (arrow := false) : CardDef :=
  { id := ⟨"review-attack"⟩
    front := {
      name := "Test attack"
      supertypes := affinity
      types := [.action]
      subtypes := if arrow then [.attack, .arrow] else [.attack]
      power := some power
      cost := some { actionPoints := 1 }
    } }

private def newWeaponAttack (card : CardDef) (kind : Subtype) :
    Option (GameState × ChainLink × ObjId) := do
  let source := weapon kind
  let (armed, id) ← placeCard (board [card, source]) payer .weapon source
  let resolved ← install armed card
  let attacking ← runActions resolved (⟨.player payer, .attackWeapon id⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return (attacking, link, id)

private def precision (card : CardDef) (piercing : Nat) (kind : Subtype) : Option Bool := do
  let (attacking, link, _) ← newWeaponAttack card kind
  let qualifies := kind == .sword || kind == .dagger
  return linkHasKeyword attacking link (.piercing piercing) == qualifies &&
    linkHasKeyword attacking link .goAgain == qualifies && attacking.activeEffects.isEmpty == qualifies

#guard [ (FabCards.DYN.DYN_076_R, 3), (FabCards.DYN.DYN_077_Y, 2), (FabCards.DYN.DYN_078_B, 1) ].all
  fun (card, piercing) => [Subtype.sword, .dagger, .hammer].all (precision card piercing · == some true)

private def knifeEdge (kind : Subtype) : Option Bool := do
  let (attacking, link, _) ← newWeaponAttack FabCards.RVD.DVR_019_Y kind
  return linkHasKeyword attacking link .goAgain == (kind == .sword)

#guard [Subtype.sword, .dagger].all (knifeEdge · == some true)

private def repeatWeapon (card : CardDef) (bonus : Int) (kind : Subtype) (accept : Bool) : Option Bool := do
  let (attacking, link, id) ← newWeaponAttack card kind
  let dealt ← hit attacking
  let choose ← resolveHit dealt
  let decided ← runActions choose (⟨.player payer, .pickMay accept⟩ :: passBoth)
  return linkAttackPower attacking link == 2 + bonus && dealt.lifeOf opponent == 28 - bonus &&
    (legalActions decided).contains ⟨.player payer, .attackWeapon id⟩ == accept

#guard [ (FabCards.MON.MON_110_R, 3), (FabCards.MON.MON_111_Y, 2), (FabCards.MON.MON_112_B, 1) ].all
  fun (card, bonus) => [true, false].all (repeatWeapon card bonus .sword · == some true)

#guard [ (FabCards.HNT.HNT_122_R, 4), (FabCards.HNT.HNT_123_Y, 3), (FabCards.HNT.HNT_124_B, 2) ].all
  fun (card, bonus) => repeatWeapon card bonus .dagger true == some true

private def attackPower (card : CardDef) (base bonus : Int) : Option Bool := do
  let attack := attackCard base []
  let settled ← install (board [card, attack]) card
  let (ready, id) ← placeInHand settled payer attack
  let attacking ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  return linkAttackPower attacking link == base + bonus && attacking.activeEffects.isEmpty == (bonus > 0)

#guard [ (FabCards.MON.MON_296_R, 3), (FabCards.MON.MON_297_Y, 2), (FabCards.MON.MON_298_B, 1) ].all
  fun (card, bonus) => attackPower card 3 bonus == some true && attackPower card 4 0 == some true

#guard attackPower FabCards.IAR.IAR_040_B 6 6 == some true
#guard attackPower FabCards.IAR.IAR_040_B 5 0 == some true

private def lace (card disease : CardDef) : Option Bool := do
  let attack := attackCard 2 [.class_ .ranger] (arrow := true)
  let bow := FabCards.OUT.Meta.OUT_093_meta
  let (armed, _) ← placeCard (board [card, attack, bow, disease]) payer .weapon bow
  let settled ← install armed card
  let (loaded, id) ← placeCard settled payer .arsenal attack
  let attacking ← runActions loaded (⟨.player payer, .playCard id⟩ :: passBoth)
  let dealt ← hit attacking
  let afflicted ← resolveHit dealt
  let [token] ← some (afflicted.zone (.player opponent .permanent)) | none
  return afflicted.lifeOf opponent == 25 && (afflicted.cardDefOf? token).any (·.id == disease.id) &&
    (afflicted.zone (.player payer .permanent)).isEmpty

#guard lace FabCards.OUT.OUT_112_R FabCards.OUT.OUT_234 == some true
#guard lace FabCards.OUT.OUT_113_R FabCards.OUT.OUT_235 == some true
#guard lace FabCards.OUT.OUT_114_R FabCards.OUT.OUT_236 == some true

private def poison (card : CardDef) (affinity : List Supertype) (amount : Int) : Option Bool := do
  let attack := attackCard 2 affinity
  let settled ← install (board [card, attack]) card
  let (ready, id) ← placeInHand settled payer attack
  let attacking ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let dealt ← hit attacking
  if amount == 0 then
    return dealt.lifeOf opponent == 28 && dealt.pendingTriggers.isEmpty &&
      !dealt.activeEffects.isEmpty
  else
    let weakened ← resolveHit dealt
    return dealt.lifeOf opponent == 28 && weakened.lifeOf opponent == 28 - amount &&
      weakened.activeEffects.isEmpty

#guard [ (FabCards.OUT.OUT_165_R, 5), (FabCards.OUT.OUT_166_Y, 4), (FabCards.OUT.OUT_167_B, 3) ].all
  fun (card, amount) => poison card [.class_ .assassin] amount == some true &&
    poison card [.class_ .ranger] amount == some true && poison card [.class_ .ninja] 0 == some true

private def spendSilver : Option Bool := do
  let silver := FabCards.EVR.EVR_195
  let drawn := attackCard 3 []
  let (deck, _) ← placeCard (board [silver, drawn]) payer .deck drawn
  let created := createTokens deck payer silver.id 1
  let [token] ← some (created.zone (.player payer .permanent)) | none
  let paid ← runActions created [⟨.player payer, .activateAbility token 0 none⟩]
  let resolved ← runActions paid passBoth
  let [inHand] ← some (resolved.zone (.player payer .hand)) | none
  return (paid.obj? token).isNone && (paid.zone (.player payer .hand)).isEmpty &&
    (paid.poolOf payer).resources == 5 && (resolved.poolOf payer).actionPoints == 2 &&
    (resolved.cardDefOf? inHand).any (·.id == drawn.id)

#guard spendSilver == some true

end FabTest.PrintedAttackModifiers
