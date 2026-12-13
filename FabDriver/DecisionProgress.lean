module

public import Fab

/-! Combat and actor-only decision data shared by the browser and the native bridge. -/

@[expose] public section

namespace FabDriver

open Fab

/-- Current selection or energy payment. Only public objects or legal pitches. -/
inductive DecisionProgress where
  /-- Selected count, upper bound, automatic final pick and public destruction targets in mode order. -/
  | selection (count limit : Nat) (automatic : Bool) (destroyTargets : List ObjId := [])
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

/-- Modal destruction choices carry the proposed pick at the end of each continuation.
Keep the mode order, including separate objects with the same name. -/
def destructionProgress (s : GameState) (modes : List Effect) : Option DecisionProgress := do
  let first :: rest := modes | none
  match first with
  | .prim (.choosePermanentsToDestroy _ (.const 0) selected ..) =>
    let next :: _ := rest | none
    let targets ← rest.mapM fun
      | .prim (.choosePermanentsToDestroy _ _ picks ..)
      | .prim (.destroyCards _ (.chooseCostBoundedAuraAndTokens _ picks)) => picks.getLast?
      | _ => none
    let limit ← match next with
      | .prim (.choosePermanentsToDestroy _ (.const left) ..) => some (selected.length + left.toNat + 1)
      | .prim (.destroyCards _ (.chooseCostBoundedAuraAndTokens (.const maximum) _)) =>
        -- Vaporize allows one non-token Aura plus up to X tokens.
        let token (id : ObjId) := (s.characteristics id).any (·.types.contains .token)
        let remaining := maximum.toNat - selected.countP token
        let cards := if targets.any (!token ·) then 1 else 0
        some (selected.length + cards + min remaining (targets.countP token))
      | _ => none
    return .selection selected.length limit false targets
  | .prim (.destroyCards _ (.namedAuraTokensForAttack limit picks)) =>
    let targets ← modes.mapM fun
      | .prim (.destroyCards _ (.namedAuraTokensForAttack _ ids)) => ids.getLast?
      | _ => none
    -- Cutting Retort can only take one token of each name.
    let names := targets.filterMap fun id => (s.characteristics id).map (·.name)
    let count := picks.length - 1
    return .selection count (min limit (count + names.eraseDups.length)) true targets
  | .prim (.destroyCards _ (.collectPermanents _ _ _ _ perHero chosenAfter)) =>
    let targets ← modes.mapM fun
      | .prim (.destroyCards _ (.collectPermanents _ _ _ ids ..)) => ids.getLast?
      | _ => none
    -- Advancing to the next hero resets the continuation's count to zero.
    let count := (if chosenAfter == 0 then perHero else chosenAfter) - 1
    return .selection count (min perHero (count + targets.length)) true targets
  | _ => none

/-- Project the cost used by the payment frame, never the printed cost of the card. -/
def decisionProgress (s : GameState) (p : PlayerId) (actions : List Action) : Option DecisionProgress :=
  let payment (cost : AssetCost) :=
    some (DecisionProgress.payment cost.resources cost.chi (actions.filterMap (pitchPreview s p)))
  match s.pending with
  | .chooseShuffleCards q remaining _ selected .. :: _ =>
    if q == p then some (.selection selected.length (selected.length + remaining) false) else none
  | .chooseDiscard q remaining _ selected .. :: _ =>
    if q == p then some (.selection selected.length (selected.length + remaining) true) else none
  | .chooseModal ctrl _ _ _ modes chooser :: _ => do
    guard (chooser.getD ctrl == p)
    destructionProgress s modes
  | .choosePitch q layer _ _ cost :: _ =>
    if q == p then payment (attackRecipientPaymentCost s p layer cost) else none
  | .choosePreventionPitch q :: .payEffectResources effect :: _ =>
    if q == p then payment { resources := effect.amount } else none
  | .choosePreventionPitch q :: .arcaneDamage _ _ _ (.pay effect) _ :: _ =>
    if q == p then payment { resources := preventionResourceCost effect } else none
  | _ => none

/-- Stable combat step names for both board protocols. -/
def combatStepStr : CombatStep → String
  | .layer => "layer"
  | .attack => "attack"
  | .defend => "defend"
  | .reaction => "reaction"
  | .damage => "damage"
  | .resolution => "resolution"
  | .close => "close"

/-- Resolve just the current hit on an immutable copy. Never choose prevention,
inspect a held shield, or treat an unresolved decision as zero damage. -/
def combatDamage? (s : GameState) (cc : CombatChain) : Option Nat := do
  let link ← cc.activeLink?
  let attack ← link.attack
  guard (link.targetsHero && link.additionalAttackRecipients.isEmpty)
  match cc.step with
  | .damage | .resolution | .close =>
    guard (!s.pending.contains (.combatStep .damage attack))
    return link.damageDealt
  | .layer => none
  | _ =>
    guard (!s.activeReplacements.any fun effect => match effect.action with
      | .lethalDamageHeldCardShield .. | .discardInstantPrevent .. => true
      | _ => false)
    guard (!s.pending.any fun frame => match frame with
      | .arcaneDamage .. => true
      | _ => false)
    guard (linkAttackExists s link)
    let (next, _) ← microStep { s with pending := [.combatStep .damage attack] }
    let resolved ← next.combat
    guard (resolved.step == .damage)
    return (← resolved.activeLink?).damageDealt

end FabDriver
