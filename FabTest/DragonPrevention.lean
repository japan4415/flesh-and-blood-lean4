module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DragonPrevention

open Fab FabCards FabTest.CruSimulationFixtures

private def miragai := UPR.UPR_012_R
private def yendurai := UPR.UPR_017_R
private def ash := UPR.UPR_043
private def sandikai := UPR.UPR_003
private def endurance : CounterKind := .named "endurance"

private def initial : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[miragai, yendurai, ash, sandikai]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def summon (s : GameState) (invocation : CardDef) : Option (GameState × ObjId) := do
  let created := createTokens s payer ash.id 1
  let material ← (created.zone (.player payer .permanent)).head?
  let (held, card) ← placeInHand created payer invocation
  let ready ← runActions held ([act (.playCard card), act (.pickObjectTarget material)] ++ passBoth)
  let dragon ← (ready.zone (.player payer .permanent)).find? (fun id =>
    (ready.cardDefOf? id).any (·.id == invocation.id))
  return (ready, dragon)

private def phantasm (earlier : List Subtype) : Option Bool := do
  let (equipped, _) ← placeCard initial payer .weapon sandikai
  let (ready, provider) ← summon equipped miragai
  let (ready, striker) ← summon ready yendurai
  let withHistory := { ready with attackSubtypesThisTurn := [(payer, earlier)] }
  let attacking ← runActions withHistory (act (.activateAbility striker 1) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let (departed, _) := destroyObjToGraveyard attacking provider
  return miragai.front.wfBool && miragai.back.any (·.wfBool) &&
    link.attackLki.subtypes.contains .dragon &&
    linkHasKeyword attacking link .phantasm == earlier.contains .dragon &&
    linkHasKeyword departed link .phantasm

#guard phantasm [.attack] == some true
#guard phantasm [.dragon] == some true

private def hit (s : GameState) (id : ObjId) (kind : DamageKind) (amount : Nat) (preventable := true) :=
  execPrim s opponent id [] (.dealDamageToLiving kind (.declared id) (.const (Int.ofNat amount)) preventable)

private def absorbs : Option Bool := do
  let (s, dragon) ← summon initial yendurai
  let (untouched, _, _) := hit s dragon .arcane 0
  let (saved, events, _) := hit untouched dragon .arcane 2
  let (wounded, residual, _) := hit s dragon .physical 4
  let (second, _, _) := hit saved dragon .generic 2
  let (unpreventable, _, _) := hit s dragon .physical 2 false
  let status := fun state => (state.obj? dragon).map (fun obj => ((livingPermanent? state dragon).map Prod.snd, obj.counterCount endurance))
  return yendurai.front.wfBool && yendurai.back.any (·.wfBool) &&
    status untouched == some (some 3, 1) && status saved == some (some 3, 0) &&
    events == [.countersEmptied dragon endurance, .damageDealtToLivingCard dragon .arcane 0] &&
    status wounded == some (some 2, 0) && residual.contains (.damageDealtToLivingCard dragon .physical 1) &&
    status second == some (some 1, 0) && status unpreventable == some (some 1, 0) &&
    saved.lifeOf payer == 40

#guard absorbs == some true

end FabTest.DragonPrevention
