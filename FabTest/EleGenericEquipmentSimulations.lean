module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria generic equipment costs and timing -/

namespace FabTest.EleGenericEquipmentSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 2, actionPoints := 3 }

private def card (name : String) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], defense := some 1 } }

private def equipment (name : String) (slot : Subtype) (speed : ActivationSpeed) (goAgain : Bool)
    (body : Effect) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.equipment], subtypes := [slot], defense := some 0, supertypes := [.generic],
               abilities := [.activated speed false {} [{ cost := .destroySelf }] none goAgain { body }] } }

private def activate (source : ObjId) : Action := ⟨.player payer, .activateAbility source 0 none⟩

-- ELE233 requires exactly one card before activation and lets the
-- player choose either card after drawing, and either deck position.
private def hat (count : Nat) (top returnedDraw : Bool) : Option Bool := do
  let modes := Effect.chooseOneL [
    .prim (.putHandOnDeck .controller .top), .prim (.putHandOnDeck .controller .bottom) ]
  let body := Effect.seqL [.prim (.draw .controller (.const 1)), modes]
  let gear := equipment "Test hand-size gated hat" .head .instant false body
  let kept := card "Test initial card in hand"
  let revealed := card "Test card drawn by hat"
  let marker := card "Test prior bottom card"
  let (equipped, source) ← placeCard (board [gear, kept, revealed, marker]) payer .head gear
  let (deck, last) ← placeCard equipped payer .deck marker
  let (held, first) ← placeCard deck payer .deck revealed
  let ready ← (List.replicate count kept).foldlM (fun state c => (placeInHand state payer c).map Prod.fst) held
  let matchesSize (state : GameState) := (state.zone (.player payer .hand)).length == 1
  if !matchesSize ready then return count != 1 && ready.locate source == some (.player payer .head) else
    let paid ← runActions ready [activate source]
    let choosing ← runActions paid passBoth
    let hand := choosing.zone (.player payer .hand)
    let wanted := if returnedDraw then revealed.id else kept.id
    let selected ← hand.find? (fun id => (choosing.cardDefOf? id).any (·.id == wanted))
    let mode := if top then 0 else 1
    let placing ← runActions choosing [⟨.player payer, .pickMode mode⟩]
    let finished ← runActions placing [⟨.player payer, .handToDeckPick selected⟩]
    let deck := finished.zone (.player payer .deck)
    let ordered := deck.filterMap finished.cardDefOf? |>.map (·.id)
    return hand.length == 2 && choosing.locate first == none && (paid.locate source).isNone &&
      !(matchesSize choosing) && (finished.locate last).isSome &&
      ordered == (if top then [wanted, marker.id] else [marker.id, wanted]) &&
      (finished.zone (.player payer .hand)).length == 1

#guard [0, 1, 2].all fun count => [true, false].all fun top => [true, false].all fun drawn =>
  hat count top drawn == some true

-- ELE234 returns a selected hand card as its cost. The equipment
-- is sacrificed, and the resources are gained only on resolution.
private def blue : Option Bool := do
  let gear := equipment "Test resource-generating chest equipment" .chest .action true
    (.prim (.gainResource .controller (.const 3)))
  let outgoing := card "Test hand card paid as additional cost"
  let kept := card "Test remaining deck marker"
  let (equipped, source) ← placeCard (board [gear, outgoing, kept]) payer .chest gear
  let (decked, top) ← placeCard equipped payer .deck kept
  let (ready, id) ← placeInHand decked payer outgoing
  let announce (state : GameState) : Option GameState := do
    if !(state.zone (.player payer .hand)).contains id then none else
      let (pending, _) ← applyFrame state (activate source)
      return { pending with pending := .chooseHandToDeck payer .bottom :: pending.pending }
  let choosing ← announce ready
  let (paid, events) ← (step 64 choosing ⟨.player payer, .handToDeckPick id⟩).toOption
  let resolved ← runActions paid passBoth
  let [_, paidCard] ← some (paid.zone (.player payer .deck)) | none
  let disclosed := events.any fun
    | .revealed .. | .madePublic .. => true
    | _ => false
  return (announce decked).isNone && (paid.locate source).isNone &&
    (choosing.poolOf payer).actionPoints == 3 && (paid.poolOf payer).actionPoints == 2 &&
    (paid.zone (.player payer .hand)).isEmpty && (paid.zone (.player payer .deck)).head? == some top &&
    (paid.cardDefOf? paidCard).any (·.id == outgoing.id) && !disclosed &&
    (paid.poolOf payer).resources == 2 && (resolved.poolOf payer).resources == 5 &&
    (resolved.poolOf payer).actionPoints == 3

#guard blue == some true

-- ELE235 gives precisely one future attack action a power increase.
private def jax : Option Bool := do
  let gear ← FabCards.throughEleDB.find? ⟨"ELE_235"⟩
  let weapon : CardDef :=
    { id := ⟨"simulation-generic-excluded-weapon"⟩
      front := { name := "Test weapon excluded from next-action bonus", types := [.weapon], subtypes := [.oneHanded],
                 power := some 2, abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let base := card "Test attack action taking bonus"
  let strike := { base with front := { base.front with subtypes := [.attack], power := some 2 } }
  let (equipped, source) ← placeCard (board [gear, weapon, strike]) payer .arms gear
  let (armed, sword) ← placeCard equipped payer .weapon weapon
  let (held, first) ← placeInHand armed payer strike
  let (ready, second) ← placeInHand held payer strike
  let paid ← runActions ready [activate source]
  let prepared ← runActions paid passBoth
  let observe (state : GameState) (action : Action) : Option (GameState × Nat) := do
    let entering ← runActions state (action :: (passBoth ++ passBoth))
    let link ← entering.combat.bind CombatChain.activeLink?
    let done ← runActions entering (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
    return (done, linkAttackPower entering link)
  let (unspent, w) ← observe prepared ⟨.player payer, .attackWeapon sword⟩
  let (spent, a) ← observe unspent ⟨.player payer, .playCard first⟩
  let (done, b) ← observe spent ⟨.player payer, .playCard second⟩
  return (paid.locate source).isNone && (prepared.poolOf payer).actionPoints == 3 &&
    w == 2 && unspent.activeEffects.length == 1 && a == 3 && spent.activeEffects.isEmpty &&
    b == 2 && done.lifeOf opponent == 23

#guard jax == some true

private inductive Prior where
  | damage | loseLife | prevented
  deriving BEq

-- ELE236 requires a positive damage event. Its granted shield affects
-- one point, expires at cleanup, and leaves life loss alone.
private def runaways (prior : Prior) (fresh : Bool) : Option Bool := do
  let aura := Effect.prim (.preventNextDamage .controller (.const 1) .thisTurn none)
  let gear := equipment "Test damage-gated generic boots" .legs .instant false aura
  let (ready, source) ← placeCard (board [gear]) payer .legs gear
  let (hurt, events, _) := match prior with
    | .loseLife => execPrim ready payer source [] (.loseLife .controller (.const 1))
    | .damage => execPrim ready opponent source [] (.dealDamage .physical (.seated payer) (.const 1))
    | .prevented =>
      let covered := (execPrim ready payer source [] (.preventNextDamage .controller (.const 1) .thisTurn none)).1
      execPrim covered opponent source [] (.dealDamage .physical (.seated payer) (.const 1))
  let qualifies := events.any fun
    | .damageDealt player _ amount => player == payer && amount > 0
    | _ => false
  if !qualifies then return prior != .damage && hurt.locate source == some (.player payer .legs) else
    let paid ← runActions hurt [activate source]
    let resolved ← runActions paid passBoth
    let before := (execPrim resolved payer source [] (.loseLife .controller (.const 1))).1
    let past ← if fresh then some before else
      ((advance 64 { before with pending := [.endTurnCleanup payer] } []).toOption).map Prod.fst
    let (first, _) := applyDamageWithPrevention past payer .arcane 2
    let (second, _) := applyDamageWithPrevention first payer .physical 1
    return prior == .damage && (paid.locate source).isNone && before.lifeOf payer == 28 &&
      first.lifeOf payer == (if fresh then 27 else 26) &&
      second.lifeOf payer == (if fresh then 26 else 25)

#guard [.damage, .loseLife, .prevented].all fun prior => [true, false].all fun fresh =>
  runaways prior fresh == some true

end FabTest.EleGenericEquipmentSimulations
