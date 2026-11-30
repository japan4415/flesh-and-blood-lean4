module

public import FabCards.ThroughOut
public import FabCards.DTD

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Dusk till Dawn. -/
def throughDtdDB : CardDB :=
  ⟨DTD.dtdCards ++ throughOutDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughDtdCatalogCodes : List String :=
  ["DTD"] ++ throughOutCatalogCodes

private theorem dtdCards_wf : (⟨DTD.dtdCards⟩ : CardDB).WF := by decide +kernel

private theorem dtdCodes : (⟨DTD.dtdCards⟩ : CardDB).catalogCodesIn ["DTD"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughDtdCatalogCodes_valid : throughDtdDB.catalogCodesIn throughDtdCatalogCodes :=
  CardDB.catalogCodesIn_append dtdCodes throughOutCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughDtdDB_wf : throughDtdDB.WF :=
  CardDB.append_wf_of_catalogCodes dtdCards_wf throughOutDB_wf
    dtdCodes throughOutCatalogCodes_valid (by decide +kernel)

end FabCards

end
