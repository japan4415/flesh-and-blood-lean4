module

public import Fab.Card.CardDB

@[expose] public section

namespace Fab

/-- Numeric order for ASCII collector IDs, with a leading digit to preserve their length. -/
def cardIdOrdinal (id : CardId) : Nat :=
  id.val.toList.foldl (fun total char => 128 * total + char.toNat) 1

/-- Adjacent comparisons suffice to certify that sorted logical IDs are distinct. -/
def adjacentIdsIncreasing : List CardId → Bool
  | first :: (second :: rest) =>
    decide (cardIdOrdinal first < cardIdOrdinal second) && adjacentIdsIncreasing (second :: rest)
  | _ => true

private theorem adjacentIdsIncreasing_pairwise :
    (l : List CardId) → adjacentIdsIncreasing l = true → l.Pairwise (fun a b => cardIdOrdinal a < cardIdOrdinal b)
  | [], _ => .nil
  | [a], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [adjacentIdsIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have next := adjacentIdsIncreasing_pairwise (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, next⟩
    intro id member
    rcases List.mem_cons.mp member with eq | inRest
    · subst id
      exact h.1
    · exact Std.lt_trans h.1 ((List.pairwise_cons.mp next).1 id inRest)

/-- Check a catalog whose generator emits card IDs in increasing order. -/
def CardDB.distinctIdsCheck (db : CardDB) : Bool :=
  adjacentIdsIncreasing (db.cards.map CardDef.id)

/-- A checked identifier list and well-formed definitions certify a catalog. -/
theorem CardDB.wf_of_distinctIdsCheck (db : CardDB) (h : db.distinctIdsCheck = true)
    (definitions : ∀ c ∈ db.cards, c.WF) : db.WF := by
  refine ⟨?_, definitions⟩
  unfold CardDB.IdsUnique
  have ordered := adjacentIdsIncreasing_pairwise _ h
  have distinct : (db.cards.map CardDef.id).Pairwise (· ≠ ·) :=
    ordered.imp fun {a b} less same => by
      subst b
      exact Std.lt_irrefl less
  exact distinct

/-- Collector-code prefix in a normalized card identifier. -/
def catalogCode (id : CardId) : String :=
  String.ofList (id.val.toList.take 3)

/-- Every ID belongs to one of the given collector-code prefixes. -/
def CardDB.catalogCodesIn (db : CardDB) (codes : List String) : Prop :=
  ∀ id ∈ db.cards.map CardDef.id, catalogCode id ∈ codes

/-- Reflect a finite prefix check into the catalog proof. -/
theorem CardDB.catalogCodesIn_of_check {db : CardDB} {codes : List String}
    (h : (db.cards.map CardDef.id).all (fun id => codes.contains (catalogCode id)) = true) :
    db.catalogCodesIn codes := by
  intro id member
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h id member)

/-- The concatenated catalog uses the union of its two proven lists of codes. -/
theorem CardDB.catalogCodesIn_append {a b : CardDB} {as bs : List String}
    (ha : a.catalogCodesIn as) (hb : b.catalogCodesIn bs) :
    (⟨a.cards ++ b.cards⟩ : CardDB).catalogCodesIn (as ++ bs) := by
  intro id member
  simp only [List.map_append, List.mem_append] at member ⊢
  exact member.elim (fun h => .inl (ha id h)) (fun h => .inr (hb id h))

/-- Disjoint prefix lists certify disjoint IDs without rechecking earlier card definitions. -/
theorem CardDB.append_wf_of_catalogCodes {a b : CardDB} {as bs : List String}
    (ha : a.WF) (hb : b.WF) (ca : a.catalogCodesIn as) (cb : b.catalogCodesIn bs)
    (separate : bs.all (fun code => !(as.contains code)) = true) :
    (⟨a.cards ++ b.cards⟩ : CardDB).WF := by
  refine CardDB.append_wf_of_separated_ids a b (fun id => as.contains (catalogCode id)) ha hb ?_ ?_
  · exact List.all_eq_true.mpr (fun id h => List.contains_iff_mem.mpr (ca id h))
  · exact List.all_eq_true.mpr (fun id h => List.all_eq_true.mp separate _ (cb id h))

end Fab

end
