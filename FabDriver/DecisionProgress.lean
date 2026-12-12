module

public import Fab

/-! Actor-only decision data shared by the browser and the native bridge. -/

@[expose] public section

namespace FabDriver

open Fab

/-- Current selection or energy payment. No candidate list or hidden card identities. -/
inductive DecisionProgress where
  /-- Selected count, upper bound and whether the last pick commits automatically. -/
  | selection (count limit : Nat) (automatic : Bool)
  /-- Generic and strict chi cost, plus deterministic yields for legal pitches only. -/
  | payment (resources chi : Nat) (yields : List (ObjId × Nat × Nat))
deriving BEq

/-- Omit an ambiguous pitch until the player orders competing replacements. -/
def pitchPreview (s : GameState) (p : PlayerId) (a : Action) :
    Option (ObjId × Nat × Nat) := do
  let .pitchCard id := a.kind | none
  guard (a.actor == .player p)
  guard ((orderedPitchResourceSources s p id).length ≤ 1)
  let face ← (s.obj? id).bind s.activeFace?
  let value ← face.pitch
  let gain := resolvePitchResources s p id face.pitchAsset value none
  return (id, gain.resources, gain.chi)

/-- Project the cost used by the payment frame, never the printed cost of the card. -/
def decisionProgress (s : GameState) (p : PlayerId) (actions : List Action) : Option DecisionProgress :=
  let payment (cost : AssetCost) :=
    some (DecisionProgress.payment cost.resources cost.chi (actions.filterMap (pitchPreview s p)))
  match s.pending with
  | .chooseShuffleCards q remaining _ selected .. :: _ =>
    if q == p then some (.selection selected.length (selected.length + remaining) false) else none
  | .chooseDiscard q remaining _ selected .. :: _ =>
    if q == p then some (.selection selected.length (selected.length + remaining) true) else none
  | .choosePitch q layer _ _ cost :: _ =>
    if q == p then payment (attackRecipientPaymentCost s p layer cost) else none
  | .choosePreventionPitch q :: .payEffectResources effect :: _ =>
    if q == p then payment { resources := effect.amount } else none
  | .choosePreventionPitch q :: .arcaneDamage _ _ _ (.pay effect) _ :: _ =>
    if q == p then payment { resources := preventionResourceCost effect } else none
  | _ => none

end FabDriver
