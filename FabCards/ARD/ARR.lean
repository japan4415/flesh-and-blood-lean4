module

public import FabCards.ARD.Meta
public import FabCards.HVY
public import FabCards.TCC
public import FabCards.WTR

/-!
# Armory Deck - Rhinar (`ARR`)

Effect IR overrides for the logical cards first printed in Armory Deck - Rhinar (2025-11-14).
-/

@[expose] public section

namespace FabCards.ARD.ARR

open Fab FabCards.ARD.Meta

/-- The Beat Chest attack condition: chest beaten this turn and no chest equipment controlled. -/
def beatChestWithoutChest : Condition :=
  .and_ .beatenChestThisTurn
    (.not_ (.zoneCountGe .controller .equipment { types := [.equipment], subtypes := [.chest] } 1))

/-- Smell Fear intimidates after a Beat Chest and empowers the next Brute attack. -/
def smellFear (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some {
      body := .seqL [
        .ifThen .beatenChestThisTurn (.prim (.intimidate .defendingHero)) .nop,
        .grant (.nextAttack { supertypes := [.class_ .brute] })
          (.grantTrigger .onAttack (some (.intimidationsThisTurn 2))
            (.grant .self_ (.addPower (.const 3)) .thisChainLink)) .thisTurn ] })

/-- Smell Fear, yellow. -/
def ARR_021_Y : CardDef := { smellFear ARR_021_Y_meta with status := .full }

/-- Smell Fear, blue. -/
def ARR_028_B : CardDef := { smellFear ARR_028_B_meta with status := .full }

/-- Echo Casque pays a resource to replace itself with a card after a Beat Chest. -/
def ARR_003 : CardDef :=
  { WTR.draftCard ARR_003_meta [
      .triggered .onBeatChest false none none {
        body := .mayPayResources .controller 1
          (.destroyThen .self_ (.prim (.draw .controller (.const 1)))) } ]
    with status := .full }

/-- Torc of Vim discounts the next Brute attack after a Beat Chest. -/
def ARR_004 : CardDef :=
  { WTR.draftCard ARR_004_meta [
      .triggered .onBeatChest false none none {
        body := .may (.destroyThen .self_ (.grant
          (.nextCardPlayed { supertypes := [.class_ .brute], types := [.action] })
          (.modifyCost (-2)) .thisTurn)) .nop } ]
    with status := .full }

/-- Trampling Trackers create an Agility token after a Beat Chest. -/
def ARR_006 : CardDef :=
  { WTR.draftCard ARR_006_meta [
      .triggered .onBeatChest false none none {
        body := .may (.destroyThen .self_ (.prim (.createToken .controller HVY.HVY_240.id 1))) .nop } ]
    with status := .full }

/-- Bare Swing grows after a successful Beat Chest when no chest equipment is controlled. -/
def bareSwing (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none (some beatChestWithoutChest) {
    body := .grant .self_ (.addPower (.const 2)) .thisChainLink }]

/-- Bare Swing, red. -/
def ARR_009_R : CardDef := { bareSwing ARR_009_R_meta with status := .full }

/-- Bare Swing, yellow. -/
def ARR_017_Y : CardDef := { bareSwing ARR_017_Y_meta with status := .full }

/-- Bare Destruction also strengthens the next Brute attack action. -/
def ARR_008_R : CardDef :=
  { WTR.draftCard ARR_008_R_meta [
      .triggered .onAttack false none (some beatChestWithoutChest) {
        body := .seqL [
          .grant .self_ (.grantKeyword .goAgain) .thisChainLink,
          .grant (.nextAttack { supertypes := [.class_ .brute], types := [.action] })
            (.addPower (.const 2)) .thisTurn ] } ]
    with status := .full }

/-- Alpha Instinct creates a Might token when discarded for a Beat Chest cost. -/
def ARR_022_B : CardDef :=
  { WTR.draftCard ARR_022_B_meta [
      .triggered (.onSelfDiscardToPayFor { keywords := [.beatChest] }) false none none {
        body := .prim (.createToken .controller TCC.TCC_105.id 1) } ]
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [ARR_003, ARR_004, ARR_006, ARR_008_R, ARR_009_R, ARR_017_Y, ARR_021_Y, ARR_022_B, ARR_028_B]

/-- Logical cards first printed in Armory Deck - Rhinar. -/
def arrCards : List CardDef :=
  [
    ARR_003_meta, ARR_004_meta, ARR_006_meta, ARR_008_R_meta, ARR_009_R_meta, ARR_017_Y_meta,
    ARR_021_Y_meta, ARR_022_B_meta, ARR_028_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.ARR

end
