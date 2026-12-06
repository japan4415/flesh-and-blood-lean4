module

public import Fab.Card.CardDef
public import FabCards.LSS.Meta
public import FabCards.PRM
public import FabCards.WTR
public import FabCards.ARC
public import FabCards.CRU
public import FabCards.DYN
public import FabCards.ELE
public import FabCards.EVR
public import FabCards.MON
public import FabCards.UPR

/-!
# LSS promo logical cards

Handwritten definitions for the special-use promos first printed by LSS. `LSS_002_Y`
(Go Bananas) predates the generated metadata and keeps its original identifier; the other
cards use the generated metadata in `FabCards.LSS.Meta`.
-/

@[expose] public section

namespace FabCards.LSS

open Fab FabCards.LSS.Meta

/-- Go Bananas, a special-use promo for social play (CR 1.9.1a). -/
def LSS_002_Y : CardDef :=
  { id := ⟨"LSS_002_Y"⟩
    front :=
      { name := "Go Bananas", supertypes := [.generic], types := [.instant]
        color := some .yellow, pitch := some 2, cost := some {}
        playEffect := some { body := .prim (.openBoosters none) } }
    sets := [⟨"LSS"⟩]
    status := .full }

/-- Diamond Hands creates a Diamond token at the end phase with enough cards in hand. -/
def LSS_008 : CardDef :=
  { WTR.draftCard LSS_008_meta [
      .triggered .onStartOfEndPhase false none (some (.handCountAtLeast 4)) {
        body := .prim (.createToken .controller FabCards.PRM.FAB.FAB_165.id 1) } ]
    with status := .full }

/-- Silversheen Needle grants Go Again to Constructs with Fabric in their name. -/
def LSS_009 : CardDef :=
  { WTR.draftCard LSS_009_meta [
      .static_ none (.allMatching .controller { subtypes := [.construct], nameContains := some "Fabric" })
        (.grantKeyword .goAgain) ]
    with status := .full }

/-- Off Cuts makes each hero destroy an equipment they control. -/
def LSS_022_B : CardDef :=
  { WTR.draftCard LSS_022_B_meta [] (some {
      body := .prim (.destroyCards .controller
        (.eachHeroDestroys { types := [.equipment] } (.const 1))) })
    with status := .full }

/-- Drinking Buddy lets each hero search a Potion or Brew item, then grants Go Again. -/
def LSS_023_R : CardDef :=
  { WTR.draftCard LSS_023_R_meta [
      .triggered .onAttack false none none {
        body := .prim (.heroGroup (.searchNamedItemIntoArenaForEachHero
          { anySubtypes := [.item], anyNameContains := ["Potion", "Brew"] })) } ]
    with status := .full }

/-- Tales of Adventure gives each other hero a token choice and creates Copper, Silver, Gold. -/
def LSS_005_B : CardDef :=
  let tokens := [UPR.UPR_042.id, ELE.ELE_109.id, ELE.ELE_110.id, DYN.DYN_244.id,
    WTR.WTR_225.id, ARC.ARC_112.id, WTR.WTR_075.id, MON.MON_186.id,
    MON.MON_104.id, CRU.CRU_075.id]
  { WTR.draftCard LSS_005_B_meta [] (some {
      body := .prim (.heroGroup (.eachOtherHeroChoosesToken tokens
        [CRU.CRU_197.id, EVR.EVR_195.id, DYN.DYN_243.id])) }) with status := .full }

/-- Frankie banishes dying equipment and can equip one from the graveyard at action speed. -/
def LSS_021 : CardDef :=
  let equipment : CardFilter := { types := [.equipment] }
  let card := WTR.draftCard LSS_021_meta [
    .activated .action true { actionPoints := 1, resources := 3 } []
      none true {
        targets := [{ kind := .cardInZone .controller .graveyard, filter := equipment }]
        body := .prim (.equipFromGraveyard (.slot 0)) } ]
  { card with
    front := { card.front with replacesEquipmentGraveyardWithBanishment := true }
    status := .full }

/-- Cards whose effect IR is transcribed on top of the generated metadata. -/
def overrides : List CardDef := [LSS_005_B, LSS_008, LSS_009, LSS_021, LSS_022_B, LSS_023_R]

/-- Logical cards first printed in the LSS promo set. -/
def lssCards : List CardDef :=
  LSS_002_Y :: Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.LSS

end
