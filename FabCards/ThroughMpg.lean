module

public import FabCards.ThroughSea
public import FabCards.MPG

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Mastery Pack Guardian and Smash Palace. -/
def throughMpgDB : CardDB :=
  ⟨MPG.mpgCards ++ throughSeaDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughMpgCatalogCodes : List String :=
  ["MPG", "SMP", "BDD"] ++ throughSeaCatalogCodes

private theorem mpgCards_wf : (⟨MPG.mpgCards⟩ : CardDB).WF :=
  CardDB.wf_of_distinctIdsCheck _ (by decide +kernel) (by decide +kernel)

private theorem mpgCodes : (⟨MPG.mpgCards⟩ : CardDB).catalogCodesIn ["MPG", "SMP", "BDD"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughMpgCatalogCodes_valid : throughMpgDB.catalogCodesIn throughMpgCatalogCodes :=
  CardDB.catalogCodesIn_append mpgCodes throughSeaCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughMpgDB_wf : throughMpgDB.WF :=
  CardDB.append_wf_of_catalogCodes mpgCards_wf throughSeaDB_wf
    mpgCodes throughSeaCatalogCodes_valid (by decide +kernel)

end FabCards

end
