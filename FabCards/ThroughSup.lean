module

public import FabCards.ThroughMpg
public import FabCards.SUP.Meta

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Super Slam. -/
def throughSupDB : CardDB :=
  ⟨SUP.Meta.allMeta ++ throughMpgDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughSupCatalogCodes : List String :=
  ["SUP"] ++ throughMpgCatalogCodes

private theorem supCards_wf : (⟨SUP.Meta.allMeta⟩ : CardDB).WF :=
  CardDB.wf_of_distinctIdsCheck _ (by decide +kernel) (by decide +kernel)

private theorem supCodes : (⟨SUP.Meta.allMeta⟩ : CardDB).catalogCodesIn ["SUP"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughSupCatalogCodes_valid : throughSupDB.catalogCodesIn throughSupCatalogCodes :=
  CardDB.catalogCodesIn_append supCodes throughMpgCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughSupDB_wf : throughSupDB.WF :=
  CardDB.append_wf_of_catalogCodes supCards_wf throughMpgDB_wf
    supCodes throughMpgCatalogCodes_valid (by decide +kernel)

end FabCards

end
