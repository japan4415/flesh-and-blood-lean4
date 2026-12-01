module

import FabCards.ELE
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabTest.CruSimulationFixtures

namespace FabTest.MultiFusionSimulations

open Fab FabTest.CruSimulationFixtures

private def earth : CardDef :=
  { id := ⟨"fusion-test-earth"⟩
    front := { name := "Earth fixture", supertypes := [.talent .earth], types := [.action], pitch := some 3 } }

private def lightning : CardDef :=
  { id := ⟨"fusion-test-lightning"⟩
    front := { name := "Lightning fixture", supertypes := [.talent .lightning], types := [.action], pitch := some 3 } }

private def dual : CardDef :=
  { id := ⟨"fusion-test-both"⟩
    front :=
      { name := "Dual-talent fixture", supertypes := [.talent .earth, .talent .lightning],
        types := [.action], pitch := some 3 } }

private def ordinary := FabCards.WTR.WTR_203_R

private def required : CardDef :=
  { id := ⟨"fusion-test-all-required"⟩
    front :=
      { name := "Require both talents", types := [.action],
        cost := some { actionPoints := 1, resources := 2 },
        playEffect := some {
          extraCosts := [{ cost := .fusion { talents := [.earth, .lightning], requiresAll := true }, optional := true }]
          body := .ifThen .additionalCostPaid (.prim (.gainLife .controller (.const 1))) .nop } } }

private def board (card : CardDef) (resources : Nat := 8) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[card, ordinary, earth, lightning, dual]⟩
      active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
      pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 2, resources }

private def pick (target : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard target⟩

private def play (target : ObjId) : Action := ⟨.player payer, .playCard target⟩

private def allow (s : GameState) (action : Action) : Bool := (legalActions s).contains action

private inductive RevealPlan where
  | decline | earth | lightning | both | dual
  deriving BEq

private def fulminate (plan : RevealPlan) : Option Bool := do
  let card := FabCards.ELE.ELE_091_Y
  let (s, source) ← placeInHand (board card) payer card
  let (s, e) ← placeInHand s payer earth
  let (s, e2) ← placeInHand s payer earth
  let (s, l) ← placeInHand s payer lightning
  let (s, d) ← placeInHand s payer dual
  let (ready, next) ← placeInHand s payer ordinary
  let paidInputs := plan != .decline
  let reveal := match plan with
    | .decline => []
    | .earth => [e]
    | .lightning => [l]
    | .dual => [d]
    | .both => [e, l]
  let offered ← runActions ready [play source, ⟨.player payer, .pickMay paidInputs⟩]
  let layer ← (offered.zone .stack).head?
  let forbidden := if plan == .both then do
    let first ← runActions offered [pick (some e)]
    return !allow first (pick (some e2)) && !allow first (pick (some next)) &&
      allow first (pick none) && allow first (pick (some l))
    else some true
  let forbidden ← forbidden
  let staging ← runActions offered (reveal.map (pick ∘ some))
  let (paid, es) ← if paidInputs then (step 64 staging (pick none)).toOption else some (staging, [])
  let recorded := es.filterMap fun
    | .revealed player id _ => if player == payer then some id else none
    | _ => none
  let result ← runActions paid passBoth
  let started ← runActions result (play next :: passBoth)
  let link ← started.combat.bind CombatChain.activeLink?
  let tags := (paid.layerMeta.get? layer.n).map (·.fusedTalents) |>.getD []
  let ePaid := plan == .earth || plan == .both || plan == .dual
  let lPaid := plan == .lightning || plan == .both || plan == .dual
  return forbidden && reveal == recorded &&
    reveal.all (fun id => (paid.zone (.player payer .hand)).contains id) &&
    tags.contains .earth == ePaid && tags.contains .lightning == lPaid &&
    linkAttackPower started link == 4 + (if ePaid then 3 else 0) &&
    linkHasKeyword started link .goAgain == lPaid

#guard [.decline, .earth, .lightning, .both, .dual].all fun plan => fulminate plan == some true

private def allRequired (oneCard : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board required 1) payer required
  let (s, e) ← placeInHand s payer earth
  let (s, l) ← placeInHand s payer lightning
  let (s, pitch) ← placeInHand s payer ordinary
  let (s, selected) ← if oneCard then placeInHand s payer dual else some (s, e)
  let deciding ← runActions s [play source, ⟨.player payer, .pickMay true⟩]
  let pitchAttempt := fun id => Action.mk (.player payer) (.pitchCard id)
  let pitched ← runActions deciding [pitchAttempt pitch]
  let first ← runActions pitched [pick (some selected)]
  let choices := if oneCard then [] else [pick (some l)]
  let result ← runActions first (choices ++ [pick none] ++ passBoth)
  return allow deciding (pitchAttempt e) == oneCard && allow deciding (pitchAttempt l) == oneCard &&
    allow deciding (pitchAttempt pitch) && !allow pitched (pick none) &&
    allow first (pick none) == oneCard && result.lifeOf payer == 25

#guard allRequired true == some true
#guard allRequired false == some true

private def cannotMeet := ({ talents := [.earth, .lightning], requiresAll := true } : FusionRequirement)

#guard !cannotMeet.canComplete [] [(⟨0⟩, [.earth]), (⟨1⟩, [.earth])]
#guard !cannotMeet.isPaidBy [(⟨0⟩, [.earth]), (⟨0⟩, [.lightning])]
#guard cannotMeet.isPaidBy [(⟨0⟩, [.earth, .lightning])]

end FabTest.MultiFusionSimulations
