module

public import FabCards.ThroughDtd
public import FabCards.TCC

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Round the Table. -/
def throughTccDB : CardDB :=
  ⟨TCC.tccCards ++ throughDtdDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughTccCatalogCodes : List String :=
  ["TCC"] ++ throughDtdCatalogCodes

private theorem tccCards_wf : (⟨TCC.tccCards⟩ : CardDB).WF := by decide +kernel

private theorem tccCodes : (⟨TCC.tccCards⟩ : CardDB).catalogCodesIn ["TCC"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughTccCatalogCodes_valid : throughTccDB.catalogCodesIn throughTccCatalogCodes :=
  CardDB.catalogCodesIn_append tccCodes throughDtdCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughTccDB_wf : throughTccDB.WF :=
  CardDB.append_wf_of_catalogCodes tccCards_wf throughDtdDB_wf
    tccCodes throughDtdCatalogCodes_valid (by decide +kernel)

end FabCards

end
