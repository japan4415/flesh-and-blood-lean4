module

public import FabCards.ThroughIar
public import FabCards.MPA

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Mastery Pack Assassin. -/
def throughMpaDB : CardDB :=
  ⟨MPA.mpaCards ++ throughIarDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughMpaCatalogCodes : List String :=
  ["MPA", "AMO"] ++ throughIarCatalogCodes

private theorem mpaCards_wf : (⟨MPA.mpaCards⟩ : CardDB).WF :=
  CardDB.wf_of_distinctIdsCheck _ (by decide +kernel) (by decide +kernel)

private theorem mpaCodes : (⟨MPA.mpaCards⟩ : CardDB).catalogCodesIn ["MPA", "AMO"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughMpaCatalogCodes_valid : throughMpaDB.catalogCodesIn throughMpaCatalogCodes :=
  CardDB.catalogCodesIn_append mpaCodes throughIarCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughMpaDB_wf : throughMpaDB.WF :=
  CardDB.append_wf_of_catalogCodes mpaCards_wf throughIarDB_wf
    mpaCodes throughIarCatalogCodes_valid (by decide +kernel)

end FabCards

end
