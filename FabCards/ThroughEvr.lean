module

public import FabCards.ThroughEle
public import FabCards.EVR

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through the Everfest booster. -/
def throughEvrDB : CardDB :=
  ⟨EVR.evrCards ++ throughEleDB.cards⟩

private def evrId (id : CardId) : Bool :=
  match id.val.toList with
  | 'E' :: 'V' :: 'R' :: '_' :: _ => true
  | _ => false

private theorem evrCards_wf : (⟨EVR.evrCards⟩ : CardDB).WF := by
  decide +kernel

private theorem evrCards_tagged : (EVR.evrCards.map CardDef.id).all evrId = true := by
  decide +kernel

private theorem throughEleCards_not_evr : (throughEleDB.cards.map CardDef.id).all
    (fun id => !evrId id) = true := by
  decide +kernel

/-- Everfest preserves unique logical IDs and static card validity. -/
theorem throughEvrDB_wf : throughEvrDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨EVR.evrCards⟩ throughEleDB evrId
    evrCards_wf throughEleDB_wf evrCards_tagged throughEleCards_not_evr

end FabCards

end
