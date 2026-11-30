module

public import FabCards.ThroughEvo
public import FabCards.HVY

@[expose] public section

namespace FabCards

open Fab

/-- Logical cards through Heavy Hitters. -/
def throughHvyDB : CardDB :=
  ⟨HVY.hvyCards ++ throughEvoDB.cards⟩

private def hvyId (id : CardId) : Bool :=
  match id.val.toList with
  | 'H' :: 'V' :: 'Y' :: '_' :: _ => true
  | _ => false

private theorem hvyCards_wf : (⟨HVY.hvyCards⟩ : CardDB).WF := by
  decide +kernel

private theorem hvyCards_tagged : (HVY.hvyCards.map CardDef.id).all hvyId = true := by
  decide +kernel

private theorem throughEvoCards_not_hvy : (throughEvoDB.cards.map CardDef.id).all
    (fun id => !hvyId id) = true := by
  decide +kernel

/-- Heavy Hitters preserves unique logical IDs and static card validity. -/
theorem throughHvyDB_wf : throughHvyDB.WF :=
  CardDB.append_wf_of_separated_ids ⟨HVY.hvyCards⟩ throughEvoDB hvyId
    hvyCards_wf throughEvoDB_wf hvyCards_tagged throughEvoCards_not_hvy

end FabCards

end
