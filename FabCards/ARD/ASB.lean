module

public import FabCards.ARD.Meta
public import FabCards.DTD
public import FabCards.WTR

/-!
# Armory Deck - Boltyn (`ASB`)

Effect IR overrides for the logical cards first printed in Armory Deck - Boltyn (2024-07-12).
-/

@[expose] public section

namespace FabCards.ARD.ASB

open Fab FabCards.ARD.Meta

/-- Offer the optional Charge and apply the reward when a matching card enters the soul. -/
def chargeDefense (base : CardDef) (reward : SoulEntryReward) : CardDef :=
  WTR.draftCard base [
    .triggered .onDefend false none none {
      body := .prim (.putHandCardIntoSoul true { reward with countsAsCharge := true }) } ]

/-- Helm of Halo's Grace draws after a yellow card is charged while defending. -/
def ASB_003 : CardDef :=
  { chargeDefense ASB_003_meta { drawIf := some { color := some .yellow } } with status := .full }

/-- Solar Plexus trades itself and a soul card for cheaper yellow plays. -/
def ASB_004 : CardDef :=
  { WTR.draftCard ASB_004_meta [
      .activated .instant false {} [{ cost := .destroySelf }, { cost := .banishCardsFromSoul 1 }]
        none false {
          body := .grant (.allMatching .controller { color := some .yellow }) (.modifyCost (-1))
            .thisTurn } ]
    with status := .full }

/-- Bracers of Bellona's Grace creates Courage after a yellow card is charged while defending. -/
def ASB_005 : CardDef :=
  { chargeDefense ASB_005_meta
      { tokenIf := some ({ color := some .yellow }, DTD.DTD_232.id) } with status := .full }

/-- Warpath of Winged Grace creates Quicken after a yellow card is charged while defending. -/
def ASB_006 : CardDef :=
  { chargeDefense ASB_006_meta
      { tokenIf := some ({ color := some .yellow }, WTR.WTR_225.id) } with status := .full }

/-- Saving Grace shrinks the attack when its controller has charged this turn. -/
def ASB_025_Y : CardDef :=
  { WTR.draftCard ASB_025_Y_meta [] (some {
      extraCosts := [{ cost := .chargeHandCard, optional := true }]
      targets := [{ kind := .attackOnChainOrQueue }]
      body := .ifThen .chargedThisTurn
        (.grant (.obj (.slot 0)) (.addPower (.const (-2))) .thisChainLink) .nop })
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef := [ASB_003, ASB_004, ASB_005, ASB_006, ASB_025_Y]

/-- Logical cards first printed in Armory Deck - Boltyn. -/
def asbCards : List CardDef :=
  [
    ASB_003_meta, ASB_004_meta, ASB_005_meta, ASB_006_meta, ASB_025_Y_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.ASB

end
