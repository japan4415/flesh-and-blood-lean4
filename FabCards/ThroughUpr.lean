module

public import FabCards.ThroughRvd
public import FabCards.UPR

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Uprising and its two launch decks. -/
def throughUprDB : CardDB :=
  ⟨UPR.uprCards ++ throughRvdDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughUprCatalogCodes : List String :=
  ["UPR"] ++ throughRvdCatalogCodes

private theorem uprCards_wf : (⟨UPR.uprCards⟩ : CardDB).WF := by decide +kernel

private theorem uprCodes : (⟨UPR.uprCards⟩ : CardDB).catalogCodesIn ["UPR"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughUprCatalogCodes_valid : throughUprDB.catalogCodesIn throughUprCatalogCodes :=
  CardDB.catalogCodesIn_append uprCodes throughRvdCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughUprDB_wf : throughUprDB.WF :=
  CardDB.append_wf_of_catalogCodes uprCards_wf throughRvdDB_wf
    uprCodes throughRvdCatalogCodes_valid (by decide +kernel)

end FabCards

end
