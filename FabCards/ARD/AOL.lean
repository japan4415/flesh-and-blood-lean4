module

public import FabCards.ARD.Meta
public import FabCards.DTD
public import FabCards.TCC
public import FabCards.WTR

/-!
# Armory Deck - Olympia (`AOL`)

Effect IR overrides for the logical cards first printed in Armory Deck - Olympia (2026-08-07).
-/

@[expose] public section

namespace FabCards.ARD.AOL

open Fab FabCards.ARD.Meta

/-- Strengthen the next Warrior attack and let it wager for Courage. -/
def bellyBuster (base : CardDef) (power : Nat) : CardDef :=
  let scope := ModScope.nextAttack { supertypes := [.class_ .warrior] }
  let wager : Effect := .may (.prim (.wager .currentAttack (.tokens [DTD.DTD_232.id]))) .nop
  { WTR.draftCard base [] (some {
      body := .seqL [
        .grant scope (.addPower (.const power)) .thisTurn,
        .grant scope (.grantTrigger .onAttack none wager) .thisTurn ] }) with status := .full }

/-- Belly Buster, red. -/
def AOL_010_R : CardDef := { bellyBuster AOL_010_R_meta 3 with status := .full }

/-- Belly Buster, blue. -/
def AOL_023_B : CardDef := { bellyBuster AOL_023_B_meta 1 with status := .full }

/-- Prizeworn equipment trades a tapped hero and itself for a token after a wager win. -/
def prizewornToken (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [
    .triggered .onWagerWin false none none {
      body := .mayTapPermanent { types := [.hero] }
        (.destroyThen .self_ (.prim (.createToken .controller token 1))) } ]

/-- Prizeworn Plating creates Vigor after a wager win. -/
def AOL_004 : CardDef := { prizewornToken AOL_004_meta TCC.TCC_107.id with status := .full }

/-- Prizeworn Gauntlet creates Courage after a wager win. -/
def AOL_005 : CardDef := { prizewornToken AOL_005_meta DTD.DTD_232.id with status := .full }

/-- Prizeworn Pathfinders can pay a resource to remove its defense counter after a wager win. -/
def AOL_006 : CardDef :=
  { WTR.draftCard AOL_006_meta [
      .triggered .onWagerWin false none none {
        body := .mayPayResources .controller 1
          (.prim (.removeCounter .self_ .minusOneDefense (.const 1))) } ]
    with status := .full }

/-- Heads Up strengthens the next sword attack and makes it dominate once wagered. -/
def AOL_014_R : CardDef :=
  let scope : ModScope := .nextAttack { subtypes := [.sword] }
  let dominate : Effect :=
    .ifThen .attackWagered (.grant .self_ (.grantKeyword .dominate) .thisChainLink) .nop
  { WTR.draftCard AOL_014_R_meta [] (some {
      body := .seqL [
        .grant scope (.addPower (.const 3)) .thisTurn,
        .grant scope (.grantTrigger .onAttack none dominate) .thisTurn ] }) with status := .full }

/-- Odds on Favorite sets up a wager whose winner searches a card onto their deck top. -/
def AOL_026_B : CardDef :=
  let scope : ModScope := .nextAttack { subtypes := [.sword] }
  let prize : WagerPrize := .searchDeckToTop
  { WTR.draftCard AOL_026_B_meta [] (some {
      body := .grant scope (.grantTrigger .onAttack none
        (.prim (.wager .currentAttack prize))) .thisTurn }) with status := .full }

/-- Visit the Prize Room trades a Gold for a Prized Galea and creates two tokens. -/
def AOL_028_B : CardDef :=
  { WTR.draftCard AOL_028_B_meta [] (some {
      body := .seqL [
        .mayDestroyPermanentsToPay .controller .gold 1
          (.prim (.equipmentOperation (.equipFromInventoryMatching
            { nameIn := ["Prized Galea"] } (some 1)))),
        .prim (.createToken .controller TCC.TCC_107.id 1),
        .prim (.createToken .controller DTD.DTD_232.id 1) ] })
    with status := .full }

/-- Cards in this product whose effect IR is transcribed. -/
def overrides : List CardDef :=
  [AOL_004, AOL_005, AOL_006, AOL_010_R, AOL_014_R, AOL_023_B, AOL_026_B, AOL_028_B]

/-- Logical cards first printed in Armory Deck - Olympia. -/
def aolCards : List CardDef :=
  [
    AOL_004_meta, AOL_005_meta, AOL_006_meta, AOL_010_R_meta, AOL_014_R_meta, AOL_023_B_meta,
    AOL_026_B_meta, AOL_028_B_meta
  ].map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ARD.AOL

end
