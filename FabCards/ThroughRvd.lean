module

public import FabCards.ThroughEvr
public import FabCards.RVD

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Classic Battles: Rhinar vs Dorinthea. -/
def throughRvdDB : CardDB :=
  ⟨RVD.rvdCards ++ throughEvrDB.cards⟩

private def classicBattlesId (id : CardId) : Bool :=
  match id.val.toList with
  | 'R' :: 'V' :: 'D' :: '_' :: _
  | 'D' :: 'V' :: 'R' :: '_' :: _ => true
  | _ => false

private theorem rvdCards_wf : (⟨RVD.rvdCards⟩ : CardDB).WF := by
  decide +kernel

private theorem rvdCards_tagged : (RVD.rvdCards.map CardDef.id).all classicBattlesId = true := by
  decide +kernel

private theorem throughEvrCards_not_rvd : (throughEvrDB.cards.map CardDef.id).all
    (fun id => !classicBattlesId id) = true := by
  decide +kernel

/-- Classic Battles preserves unique logical IDs and static card validity. -/
theorem throughRvdDB_wf : throughRvdDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨RVD.rvdCards⟩ throughEvrDB classicBattlesId
    rvdCards_wf throughEvrDB_wf rvdCards_tagged throughEvrCards_not_rvd

end FabCards

end
