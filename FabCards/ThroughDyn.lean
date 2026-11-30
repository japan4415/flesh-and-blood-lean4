module

public import FabCards.ThroughUpr
public import FabCards.DYN

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Dynasty. -/
def throughDynDB : CardDB :=
  ⟨DYN.dynCards ++ throughUprDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughDynCatalogCodes : List String :=
  ["DYN"] ++ throughUprCatalogCodes

private theorem dynCards_wf : (⟨DYN.dynCards⟩ : CardDB).WF := by decide +kernel

private theorem dynCodes : (⟨DYN.dynCards⟩ : CardDB).catalogCodesIn ["DYN"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughDynCatalogCodes_valid : throughDynDB.catalogCodesIn throughDynCatalogCodes :=
  CardDB.catalogCodesIn_append dynCodes throughUprCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughDynDB_wf : throughDynDB.WF :=
  CardDB.append_wf_of_catalogCodes dynCards_wf throughUprDB_wf
    dynCodes throughUprCatalogCodes_valid (by decide +kernel)

end FabCards

end
