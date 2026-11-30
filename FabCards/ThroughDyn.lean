module

public import FabCards.ThroughUpr
public import FabCards.DYN

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Dynasty. -/
def throughDynDB : CardDB :=
  ⟨DYN.dynCards ++ throughUprDB.cards⟩

private def dynId (id : CardId) : Bool :=
  match id.val.toList with
  | 'D' :: 'Y' :: 'N' :: '_' :: _ => true
  | _ => false

private theorem dynCards_wf : (⟨DYN.dynCards⟩ : CardDB).WF := by
  decide +kernel

private theorem dynCards_tagged : (DYN.dynCards.map CardDef.id).all dynId = true := by
  decide +kernel

private theorem throughUprCards_not_dyn : (throughUprDB.cards.map CardDef.id).all
    (fun id => !dynId id) = true := by
  decide +kernel

/-- Dynasty preserves unique logical IDs and static card validity. -/
theorem throughDynDB_wf : throughDynDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨DYN.dynCards⟩ throughUprDB dynId
    dynCards_wf throughUprDB_wf dynCards_tagged throughUprCards_not_dyn

end FabCards

end
