module

public import FabCards.ThroughSup
public import FabCards.PEN

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Compendium of Rathe. -/
def throughPenDB : CardDB :=
  ⟨PEN.penCards ++ throughSupDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughPenCatalogCodes : List String :=
  ["PEN"] ++ throughSupCatalogCodes

private theorem penCards_wf : (⟨PEN.penCards⟩ : CardDB).WF :=
  CardDB.wf_of_distinctIdsCheck _ (by decide +kernel) (by decide +kernel)

private theorem penCodes : (⟨PEN.penCards⟩ : CardDB).catalogCodesIn ["PEN"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughPenCatalogCodes_valid : throughPenDB.catalogCodesIn throughPenCatalogCodes :=
  CardDB.catalogCodesIn_append penCodes throughSupCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughPenDB_wf : throughPenDB.WF :=
  CardDB.append_wf_of_catalogCodes penCards_wf throughSupDB_wf
    penCodes throughSupCatalogCodes_valid (by decide +kernel)

end FabCards

end
