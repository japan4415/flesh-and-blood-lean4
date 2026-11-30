module

public import FabCards.ThroughMst
public import FabCards.FST

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through 1st Strike. -/
def throughFstDB : CardDB :=
  ⟨FST.firstStrikeCards ++ throughMstDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughFstCatalogCodes : List String :=
  ["AUR", "TER"] ++ throughMstCatalogCodes

private theorem fstCards_wf : (⟨FST.firstStrikeCards⟩ : CardDB).WF := by decide +kernel

private theorem fstCodes : (⟨FST.firstStrikeCards⟩ : CardDB).catalogCodesIn ["AUR", "TER"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughFstCatalogCodes_valid : throughFstDB.catalogCodesIn throughFstCatalogCodes :=
  CardDB.catalogCodesIn_append fstCodes throughMstCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughFstDB_wf : throughFstDB.WF :=
  CardDB.append_wf_of_catalogCodes fstCards_wf throughMstDB_wf
    fstCodes throughMstCatalogCodes_valid (by decide +kernel)

end FabCards

end
