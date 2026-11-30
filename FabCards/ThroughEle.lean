module

public import FabCards.ThroughMon
public import FabCards.ELE

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through the Tales of Aria booster and its three launch decks. -/
def throughEleDB : CardDB :=
  ⟨ELE.eleCards ++ throughMonDB.cards⟩

private def eleId (id : CardId) : Bool :=
  match id.val.toList with
  | 'E' :: 'L' :: 'E' :: '_' :: _ => true
  | _ => false

private theorem eleCards_wf : (⟨ELE.eleCards⟩ : CardDB).WF := by
  decide +kernel

private theorem eleCards_tagged : (ELE.eleCards.map CardDef.id).all eleId = true := by
  decide +kernel

private theorem throughMonCards_not_ele : (throughMonDB.cards.map CardDef.id).all
    (fun id => !eleId id) = true := by
  decide +kernel

/-- Tales of Aria preserves unique logical IDs and static card validity. -/
theorem throughEleDB_wf : throughEleDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨ELE.eleCards⟩ throughMonDB eleId
    eleCards_wf throughMonDB_wf eleCards_tagged throughMonCards_not_ele

end FabCards

end
