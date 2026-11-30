module

public import FabCards.ThroughEvr
public import FabCards.RVD

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Classic Battles: Rhinar vs Dorinthea. -/
def throughRvdDB : CardDB :=
  ⟨RVD.rvdCards ++ throughEvrDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughRvdCatalogCodes : List String :=
  ["RVD", "DVR"] ++ throughEvrCatalogCodes

private theorem rvdCards_wf : (⟨RVD.rvdCards⟩ : CardDB).WF := by decide +kernel

private theorem rvdCodes : (⟨RVD.rvdCards⟩ : CardDB).catalogCodesIn ["RVD", "DVR"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughRvdCatalogCodes_valid : throughRvdDB.catalogCodesIn throughRvdCatalogCodes :=
  CardDB.catalogCodesIn_append rvdCodes throughEvrCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughRvdDB_wf : throughRvdDB.WF :=
  CardDB.append_wf_of_catalogCodes rvdCards_wf throughEvrDB_wf
    rvdCodes throughEvrCatalogCodes_valid (by decide +kernel)

end FabCards

end
