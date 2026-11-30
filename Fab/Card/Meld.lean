module

public import Fab.Card.CardDef

/-! # Split-card declarations and characteristic views (CR 8.3.38, 9.2) -/

@[expose] public section

namespace Fab

/-- How a split card with **Meld** is played (CR 8.3.38). -/
inductive MeldMode where
  /-- Play only the left (primary/front) half. -/
  | left
  /-- Play only the right (`splitRight`) half. -/
  | right
  /-- Meld: pay combined cost to play both halves; right resolves first, then left (CR 8.3.38). -/
  | both
deriving DecidableEq, Repr, Hashable

/-- Whether card `c` supports Meld (has a `splitRight` face and `.meld` keyword) (CR 8.3.38). -/
def CardDef.canMeld (c : CardDef) : Bool :=
  c.splitRight.isSome && c.front.keywords.contains .meld

/-- Effective `AssetCost` of playing split/Meld card `c` in mode `m` (CR 8.3.38). -/
def meldEffectiveCost (c : CardDef) (m : MeldMode) : AssetCost :=
  let lCost := c.front.cost.getD {}
  let rCost := (c.splitRight.bind (·.cost)).getD {}
  match m with
  | .left => lCost
  | .right => rCost
  | .both => { lCost.add rCost with actionPoints := max lCost.actionPoints rCost.actionPoints }

/-- Effective name of split/Meld card `c` in mode `m` (CR 8.3.38). -/
def meldEffectiveName (c : CardDef) (m : MeldMode) : String :=
  match m with
  | .left => c.front.name
  | .right => (c.splitRight.map (·.name)).getD c.front.name
  | .both => c.front.name ++ " // " ++ (c.splitRight.map (·.name)).getD ""

/-- Resolution effects of split/Meld card `c` in mode `m`: when melded (`.both`), the **right**
half resolves before the **left** half (CR 8.3.38). -/
def meldResolveEffects (c : CardDef) (m : MeldMode) : List Effect :=
  let lEff := match c.front.playEffect with | some ed => ed.body | none => .nop
  let rEff := match c.splitRight.bind (·.playEffect) with | some ed => ed.body | none => .nop
  match m with
  | .left => [lEff]
  | .right => [rEff]
  | .both => [rEff, lEff]

/-- Available declarations of the selected face(s) for a split card (CR 9.2.3). -/
def CardDef.meldModes (c : CardDef) : List MeldMode :=
  match c.splitRight with
  | none => [.left]
  | some _ => if c.canMeld then [.left, .right, .both] else [.left, .right]

/-- Keep each half's effect in rules order when melding a simple split action. -/
def meldCombinedEffect (left right : Option EffectDef) : Option EffectDef :=
  match left, right with
  | none, other | other, none => other
  | some a, some b =>
    some { targets := b.targets ++ a.targets, extraCosts := b.extraCosts ++ a.extraCosts
           body := .seqL [b.body, a.body] }

/-- Combined printed characteristics of a split card outside the stack (CR 9.2.2).
The printed cost is shared. Meld changes the cost to play the card. -/
def CardDef.combinedSplitFace (c : CardDef) : CardFace :=
  match c.splitRight with
  | none => c.front
  | some right =>
    { c.front with
      name := meldEffectiveName c .both
      splitNames := [c.front.name, right.name]
      supertypes := (c.front.supertypes ++ right.supertypes).eraseDups
      types := (c.front.types ++ right.types).eraseDups
      subtypes := (c.front.subtypes ++ right.subtypes).eraseDups
      keywords := c.front.keywords ++ right.keywords
      abilities := right.abilities ++ c.front.abilities
      playEffect := meldCombinedEffect c.front.playEffect right.playEffect }

/-- Present only the declared properties of a split card on the stack (CR 9.2.3). -/
def CardDef.declaredSplitFace (c : CardDef) : MeldMode → CardFace
  | .left => c.front
  | .right => c.splitRight.getD c.front
  | .both => c.combinedSplitFace

/-- Names a particular split-card declaration exposes for name choices (CR 9.2.2b, 9.2.3). -/
def CardDef.splitNames (c : CardDef) (mode : Option MeldMode) : List String :=
  match mode with
  | some .left => [c.front.name]
  | some .right => [(c.splitRight.getD c.front).name]
  | some .both | none => c.front.name :: (c.splitRight.map (·.name)).toList

end Fab

end
