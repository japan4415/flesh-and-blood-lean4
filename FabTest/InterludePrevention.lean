module

import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.InterludePrevention

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩
private def defeated : PlayerId := ⟨3⟩
private def copper : CardDef := CRU.CRU_197

private def board (card : CardDef) : GameState :=
  let initial : GameState :=
    { config := { format := .upf, mode := .upf 4 }, cards := ⟨[card, copper]⟩
      turn := 3, active := some payer, turnOrder := [payer, opponent, third, defeated]
      phase := .actionPhase, pending := [.priority payer 0] }
  let alive := ((initial.setLife payer 30).setLife opponent 30).setLife third 30
  alive.setPool payer { actionPoints := 3, resources := 5 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def copperCount (s : GameState) : Nat :=
  (s.zone (.player payer .permanent)).countP (fun id => (s.cardDefOf? id).any (·.id == copper.id))

private def interlude (card : CardDef) (amount : Nat) (target : PlayerId) (kind : DamageKind) :
    Option Bool := do
  let (s, hand) ← placeInHand (board card) payer card
  let onStack ← runActions s [act (.playCard hand)]
  let choose ← runActions onStack (passBoth ++ [⟨.player third, .pass⟩, ⟨.player defeated, .pass⟩])
  let .chooseModal chooser _ _ _ options _ :: _ := choose.pending | none
  let selected ← options.findIdx? fun effect =>
    match effect with
    | .prim (.preventDamageOnce (.seated p) (.const n) none token none false) =>
      p == target && n == Int.ofNat amount && token == (if target == payer then none else some copper.id)
    | _ => false
  let shielded ← runActions choose [act (.pickMode selected)]
  let other := if target == third then opponent else third
  let unrelated := (applyDamageWithPrevention shielded other kind 2).1
  let stopped := (applyDamageWithPrevention unrelated target kind (amount + 1)).1
  let next := (applyDamageWithPrevention stopped target kind 2).1
  return card.wfBool && chooser == payer && options.length == 3 &&
    shielded.activeReplacements.length == 1 && unrelated.activeReplacements.length == 1 &&
    unrelated.lifeOf other == 28 && stopped.lifeOf target == 29 && next.lifeOf target == 27 &&
    stopped.activeReplacements.isEmpty && copperCount next == (if target == payer then 0 else 1)

#guard [(TCC.TCC_058_R, 3), (TCC.TCC_062_Y, 2), (TCC.TCC_075_B, 1)].all fun (card, amount) =>
  [payer, opponent, third].all fun target => [DamageKind.arcane, .physical].all fun kind =>
    interlude card amount target kind == some true

end FabTest.InterludePrevention
