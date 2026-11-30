module

public import FabCards.ThroughHvy
public import FabCards.MST

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Part the Mistveil. -/
def throughMstDB : CardDB :=
  ⟨MST.mstCards ++ throughHvyDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughMstCatalogCodes : List String :=
  ["MST"] ++ throughHvyCatalogCodes

private theorem mstCards_wf : (⟨MST.mstCards⟩ : CardDB).WF := by decide +kernel

private theorem mstCodes : (⟨MST.mstCards⟩ : CardDB).catalogCodesIn ["MST"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughMstCatalogCodes_valid : throughMstDB.catalogCodesIn throughMstCatalogCodes :=
  CardDB.catalogCodesIn_append mstCodes throughHvyCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughMstDB_wf : throughMstDB.WF :=
  CardDB.append_wf_of_catalogCodes mstCards_wf throughHvyDB_wf
    mstCodes throughHvyCatalogCodes_valid (by decide +kernel)

end FabCards

end
