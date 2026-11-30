module

public import FabCards.ThroughMpw
public import FabCards.IAR

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Usurp the Shadow Throne. -/
def throughIarDB : CardDB :=
  ⟨IAR.iarCards ++ throughMpwDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughIarCatalogCodes : List String :=
  ["IAR"] ++ throughMpwCatalogCodes

private theorem iarCards_wf : (⟨IAR.iarCards⟩ : CardDB).WF :=
  CardDB.wf_of_distinctIdsCheck _ (by decide +kernel) (by decide +kernel)

private theorem iarCodes : (⟨IAR.iarCards⟩ : CardDB).catalogCodesIn ["IAR"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughIarCatalogCodes_valid : throughIarDB.catalogCodesIn throughIarCatalogCodes :=
  CardDB.catalogCodesIn_append iarCodes throughMpwCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughIarDB_wf : throughIarDB.WF :=
  CardDB.append_wf_of_catalogCodes iarCards_wf throughMpwDB_wf
    iarCodes throughMpwCatalogCodes_valid (by decide +kernel)

end FabCards

end
