module

public import FabCards.ThroughPen
public import FabCards.OMN

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Omens of the Third Age. -/
def throughOmnDB : CardDB :=
  ⟨OMN.omnCards ++ throughPenDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughOmnCatalogCodes : List String :=
  ["OMN"] ++ throughPenCatalogCodes

private theorem omnCards_wf : (⟨OMN.omnCards⟩ : CardDB).WF :=
  CardDB.wf_of_distinctIdsCheck _ (by decide +kernel) (by decide +kernel)

private theorem omnCodes : (⟨OMN.omnCards⟩ : CardDB).catalogCodesIn ["OMN"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughOmnCatalogCodes_valid : throughOmnDB.catalogCodesIn throughOmnCatalogCodes :=
  CardDB.catalogCodesIn_append omnCodes throughPenCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughOmnDB_wf : throughOmnDB.WF :=
  CardDB.append_wf_of_catalogCodes omnCards_wf throughPenDB_wf
    omnCodes throughPenCatalogCodes_valid (by decide +kernel)

end FabCards

end
