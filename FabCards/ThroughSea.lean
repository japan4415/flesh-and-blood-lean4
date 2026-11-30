module

public import FabCards.ThroughHnt
public import FabCards.SEA

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through High Seas. -/
def throughSeaDB : CardDB :=
  ⟨SEA.seaCards ++ throughHntDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughSeaCatalogCodes : List String :=
  ["SEA", "AGB"] ++ throughHntCatalogCodes

private theorem seaCards_wf : (⟨SEA.seaCards⟩ : CardDB).WF :=
  CardDB.wf_of_distinctIdsCheck _ (by decide +kernel) (by decide +kernel)

private theorem seaCodes : (⟨SEA.seaCards⟩ : CardDB).catalogCodesIn ["SEA", "AGB"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughSeaCatalogCodes_valid : throughSeaDB.catalogCodesIn throughSeaCatalogCodes :=
  CardDB.catalogCodesIn_append seaCodes throughHntCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughSeaDB_wf : throughSeaDB.WF :=
  CardDB.append_wf_of_catalogCodes seaCards_wf throughHntDB_wf
    seaCodes throughHntCatalogCodes_valid (by decide +kernel)

end FabCards

end
