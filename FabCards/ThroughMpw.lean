module

public import FabCards.ThroughOmn
public import FabCards.MPW.Meta

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Mastery Pack Warrior. -/
def throughMpwDB : CardDB :=
  ⟨MPW.Meta.allMeta ++ throughOmnDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughMpwCatalogCodes : List String :=
  ["MPW", "DDD"] ++ throughOmnCatalogCodes

private theorem mpwCards_wf : (⟨MPW.Meta.allMeta⟩ : CardDB).WF :=
  CardDB.wf_of_distinctIdsCheck _ (by decide +kernel) (by decide +kernel)

private theorem mpwCodes : (⟨MPW.Meta.allMeta⟩ : CardDB).catalogCodesIn ["MPW", "DDD"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughMpwCatalogCodes_valid : throughMpwDB.catalogCodesIn throughMpwCatalogCodes :=
  CardDB.catalogCodesIn_append mpwCodes throughOmnCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughMpwDB_wf : throughMpwDB.WF :=
  CardDB.append_wf_of_catalogCodes mpwCards_wf throughOmnDB_wf
    mpwCodes throughOmnCatalogCodes_valid (by decide +kernel)

end FabCards

end
