module

public import FabCards.ThroughFst
public import FabCards.ROS

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Rosetta. -/
def throughRosDB : CardDB :=
  ⟨ROS.rosCards ++ throughFstDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughRosCatalogCodes : List String :=
  ["ROS"] ++ throughFstCatalogCodes

private theorem rosCards_wf : (⟨ROS.rosCards⟩ : CardDB).WF := by decide +kernel

private theorem rosCodes : (⟨ROS.rosCards⟩ : CardDB).catalogCodesIn ["ROS"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughRosCatalogCodes_valid : throughRosDB.catalogCodesIn throughRosCatalogCodes :=
  CardDB.catalogCodesIn_append rosCodes throughFstCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughRosDB_wf : throughRosDB.WF :=
  CardDB.append_wf_of_catalogCodes rosCards_wf throughFstDB_wf
    rosCodes throughFstCatalogCodes_valid (by decide +kernel)

end FabCards

end
