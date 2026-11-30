module

public import FabCards.ThroughWtr
public import FabCards.LSS
public import FabCards.ARC

@[expose] public section

namespace FabCards

open Fab

/-- Arcane Rising cards and the special-use promo registered before their release. -/
def throughArcAdditions : List CardDef :=
  LSS.LSS_002_Y :: ARC.arcCards

/-- Verified logical cards and special-use promos registered through Arcane Rising so far. -/
def throughArcDB : CardDB :=
  ⟨throughArcAdditions ++ throughWtrDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughArcCatalogCodes : List String :=
  ["ARC", "LSS"] ++ throughWtrCatalogCodes

private theorem arcCards_wf : (⟨throughArcAdditions⟩ : CardDB).WF := by decide +kernel

private theorem arcCodes : (⟨throughArcAdditions⟩ : CardDB).catalogCodesIn ["ARC", "LSS"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughArcCatalogCodes_valid : throughArcDB.catalogCodesIn throughArcCatalogCodes :=
  CardDB.catalogCodesIn_append arcCodes throughWtrCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughArcDB_wf : throughArcDB.WF :=
  CardDB.append_wf_of_catalogCodes arcCards_wf throughWtrDB_wf
    arcCodes throughWtrCatalogCodes_valid (by decide +kernel)

end FabCards

end
