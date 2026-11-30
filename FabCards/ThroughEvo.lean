module

public import FabCards.ThroughTcc
public import FabCards.EVO

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Bright Lights. -/
def throughEvoDB : CardDB :=
  ⟨EVO.evoCards ++ throughTccDB.cards⟩

private def evoId (id : CardId) : Bool :=
  match id.val.toList with
  | 'E' :: 'V' :: 'O' :: '_' :: _ => true
  | _ => false

private theorem evoCards_wf : (⟨EVO.evoCards⟩ : CardDB).WF := by
  decide +kernel

private theorem evoCards_tagged : (EVO.evoCards.map CardDef.id).all evoId = true := by
  decide +kernel

private theorem throughTccCards_not_evo : (throughTccDB.cards.map CardDef.id).all
    (fun id => !evoId id) = true := by
  decide +kernel

/-- Bright Lights preserves unique logical IDs and static card validity. -/
theorem throughEvoDB_wf : throughEvoDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨EVO.evoCards⟩ throughTccDB evoId
    evoCards_wf throughTccDB_wf evoCards_tagged throughTccCards_not_evo

end FabCards

end
