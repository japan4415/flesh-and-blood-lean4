module

public import FabCards.ThroughRos
public import FabCards.HNT
public import FabCards.CatalogProof

@[expose] public section

namespace FabCards

open Fab

/-- Collector-code prefixes through Rosetta, including the earlier promo and launch decks. -/
def throughRosCatalogCodes : List String :=
  ["ROS", "AUR", "TER", "MST", "HVY", "EVO", "TCC", "DTD", "OUT", "DYN", "UPR", "RVD", "DVR",
   "EVR", "ELE", "MON", "BOL", "CHN", "LEV", "PSM", "CRU", "ARC", "LSS", "IRA", "WTR"]

set_option maxHeartbeats 800000 in
/-- Check ID prefixes on each source release before combining them. -/
theorem throughRosCatalogCodes_valid : throughRosDB.catalogCodesIn throughRosCatalogCodes := by
  unfold throughRosCatalogCodes
  refine CardDB.catalogCodesIn_append (a := ⟨ROS.rosCards⟩) (b := throughFstDB)
    (as := ["ROS"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨FST.firstStrikeCards⟩) (b := throughMstDB)
    (as := ["AUR", "TER"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨MST.mstCards⟩) (b := throughHvyDB)
    (as := ["MST"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨HVY.hvyCards⟩) (b := throughEvoDB)
    (as := ["HVY"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨EVO.evoCards⟩) (b := throughTccDB)
    (as := ["EVO"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨TCC.tccCards⟩) (b := throughDtdDB)
    (as := ["TCC"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨DTD.dtdCards⟩) (b := throughOutDB)
    (as := ["DTD"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨OUT.outCards⟩) (b := throughDynDB)
    (as := ["OUT"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨DYN.dynCards⟩) (b := throughUprDB)
    (as := ["DYN"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨UPR.uprCards⟩) (b := throughRvdDB)
    (as := ["UPR"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨RVD.rvdCards⟩) (b := throughEvrDB)
    (as := ["RVD", "DVR"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨EVR.evrCards⟩) (b := throughEleDB)
    (as := ["EVR"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨ELE.eleCards⟩) (b := throughMonDB)
    (as := ["ELE"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨MON.monCards⟩) (b := throughCruDB)
    (as := ["MON", "BOL", "CHN", "LEV", "PSM"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨CRU.cruCards⟩) (b := throughArcDB)
    (as := ["CRU"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨throughArcAdditions⟩) (b := throughWtrDB)
    (as := ["ARC", "LSS"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  refine CardDB.catalogCodesIn_append (a := ⟨IRA.iraCards⟩) (b := wtrDB)
    (as := ["IRA"]) (CardDB.catalogCodesIn_of_check (by decide +kernel)) ?_
  exact CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Logical cards through The Hunted. -/
def throughHntDB : CardDB :=
  ⟨HNT.hntCards ++ throughRosDB.cards⟩

/-- The collector-code prefixes guaranteed by the cumulative card database. -/
def throughHntCatalogCodes : List String :=
  ["HNT", "ARK"] ++ throughRosCatalogCodes

private theorem hntCards_wf : (⟨HNT.hntCards⟩ : CardDB).WF := by
  decide +kernel

private theorem hntCodes : (⟨HNT.hntCards⟩ : CardDB).catalogCodesIn ["HNT", "ARK"] :=
  CardDB.catalogCodesIn_of_check (by decide +kernel)

/-- Every logical ID uses a recorded collector-code prefix. -/
theorem throughHntCatalogCodes_valid : throughHntDB.catalogCodesIn throughHntCatalogCodes :=
  CardDB.catalogCodesIn_append hntCodes throughRosCatalogCodes_valid

/-- The cumulative catalog preserves unique logical IDs and static card validity. -/
theorem throughHntDB_wf : throughHntDB.WF :=
  CardDB.append_wf_of_catalogCodes hntCards_wf throughRosDB_wf
    hntCodes throughRosCatalogCodes_valid (by decide +kernel)

end FabCards

end
