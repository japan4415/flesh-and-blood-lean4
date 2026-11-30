module

public import FabCards.ThroughOut
public import FabCards.DTD

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Dusk till Dawn. -/
def throughDtdDB : CardDB :=
  ⟨DTD.dtdCards ++ throughOutDB.cards⟩

private def dtdId (id : CardId) : Bool :=
  match id.val.toList with
  | 'D' :: 'T' :: 'D' :: '_' :: _ => true
  | _ => false

private theorem dtdCards_wf : (⟨DTD.dtdCards⟩ : CardDB).WF := by
  decide +kernel

private theorem dtdCards_tagged : (DTD.dtdCards.map CardDef.id).all dtdId = true := by
  decide +kernel

private theorem throughOutCards_not_dtd : (throughOutDB.cards.map CardDef.id).all
    (fun id => !dtdId id) = true := by
  decide +kernel

/-- Dusk till Dawn preserves unique logical IDs and static card validity. -/
theorem throughDtdDB_wf : throughDtdDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨DTD.dtdCards⟩ throughOutDB dtdId
    dtdCards_wf throughOutDB_wf dtdCards_tagged throughOutCards_not_dtd

end FabCards

end
