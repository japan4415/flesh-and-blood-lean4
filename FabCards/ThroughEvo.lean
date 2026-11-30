module

public import FabCards.ThroughTcc
public import FabCards.EVO

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Bright Lights. -/
def throughEvoDB : CardDB :=
  ⟨EVO.evoCards ++ throughTccDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughEvoCatalogCodes : List String :=
  ["EVO"] ++ throughTccCatalogCodes

private theorem evoCards_wf : (⟨EVO.evoCards⟩ : CardDB).WF := by decide +kernel

private theorem evoCodes : (⟨EVO.evoCards⟩ : CardDB).catalogCodesIn ["EVO"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughEvoCatalogCodes_valid : throughEvoDB.catalogCodesIn throughEvoCatalogCodes :=
  CardDB.catalogCodesIn_append evoCodes throughTccCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughEvoDB_wf : throughEvoDB.WF :=
  CardDB.append_wf_of_catalogCodes evoCards_wf throughTccDB_wf
    evoCodes throughTccCatalogCodes_valid (by decide +kernel)

end FabCards

end
