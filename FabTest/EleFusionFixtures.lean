module

public import FabTest.CruSimulationFixtures
public meta import FabTest.CruSimulationFixtures

/-! # Shared reveal-cost fixtures for Tales of Aria -/

@[expose] public section

open Fab

namespace FabTest.EleFusionFixtures

/-- Each selected card can pay for one distinct matching supertype, while
its other supertypes can also satisfy the overall Fusion requirement. -/
def assignReveals (matchesTypes : List (List Supertype)) (free : List Supertype) : Bool :=
  match matchesTypes with
  | [] => true
  | types :: rest =>
    free.any fun tag => types.contains tag && assignReveals rest (free.erase tag)

/-- Collect the relevant types of a card in the payer's hand. -/
def revealedTypes (state : GameState) (player : PlayerId) (required : List Supertype) (id : ObjId) :
    Option (List Supertype) := do
  if !(state.zone (.player player .hand)).contains id then none else
    let face ← state.objectFace? id
    some (required.filter face.supertypes.contains)

/-- Validate the complete set of revealed cards in a single Fusion payment. -/
def canFuseWith (state : GameState) (player : PlayerId) (required : List Supertype)
    (requiresAll : Bool) (selection : List ObjId) : Bool :=
  !selection.isEmpty && selection == selection.eraseDups &&
    (selection.mapM (revealedTypes state player required)).any fun drawn =>
      assignReveals drawn required &&
        (!requiresAll || required.all (drawn.flatten.contains ·))

/-- Stage a Fusion reveal during announcement using the interpreter's
ordinary multi-card selection and public reveal reporting. -/
def playWithFusion (state : GameState) (player : PlayerId) (id : ObjId)
    (required : List Supertype) (requiresAll : Bool) (selection : List ObjId) :
    Option (GameState × List Event) := do
  let action : Action := ⟨.player player, .playCard id⟩
  let (announced, events) ← applyFrame state action
  let layer ← (announced.zone .stack).head?
  if selection.isEmpty then (advance 64 announced events).toOption else
    if !canFuseWith announced player required requiresAll selection then none else
      let targetZone := Zone.player player .hand
      let candidates := (announced.zone targetZone).filter fun card =>
        (revealedTypes announced player required card).any (fun tags => !tags.isEmpty)
      let choice : DeckSearchChoice :=
        { destination := targetZone, reveal := true, mayFail := true, shuffleAfter := false
          searchesDeck := false }
      let frame := Frame.chooseShuffleCards player required.length candidates [] false (some choice)
      let staged := { announced with pending := [frame] }
      let selecting ← FabTest.CruSimulationFixtures.runActions staged
        (selection.map fun card => ⟨.player player, .pickShuffleCard (some card)⟩)
      let confirm : Action := ⟨.player player, .pickShuffleCard none⟩
      let (revealed, publicEvents) ← (step 64 selecting confirm).toOption
      let info := revealed.layerMeta.getD layer.n { controller := player }
      let paid := { revealed with
        pending := announced.pending
        layerMeta := revealed.layerMeta.insert layer.n { info with additionalCostPaid := true } }
      (advance 64 paid (events ++ publicEvents)).toOption

/-- Give a fixture a real single-talent Fusion cost, preserving its existing effects. -/
def withSingleFusionCost (card : CardDef) (talent : Talent) : CardDef :=
  let effect := card.front.playEffect.getD {}
  let costed := { effect with extraCosts := [{ cost := .singleFusion talent, optional := true }] }
  { card with front := { card.front with playEffect := some costed } }

/-- Pay or decline the announced single-talent Fusion through the ordinary play frames. -/
def playSingleFusion (state : GameState) (player : PlayerId) (card witness : ObjId)
    (accept : Bool) : Option (GameState × List Event) := do
  let chosen ← FabTest.CruSimulationFixtures.runActions state
    [⟨.player player, .playCard card⟩, ⟨.player player, .pickMay accept⟩]
  if accept then (step 64 chosen ⟨.player player, .pickHandCostCard witness⟩).toOption
  else some (chosen, [])

end FabTest.EleFusionFixtures

end
