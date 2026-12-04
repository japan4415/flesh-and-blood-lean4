module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.UprAlluvionConstellas

open Fab FabCards FabTest.CruSimulationFixtures

private def staff (subtype : Subtype) (name : String) : CardDef :=
  { id := ⟨name⟩, front := {
    name, types := [.weapon], subtypes := [subtype], power := some 0,
    abilities := [.activated .instant false { resources := 3 } [] none false {
      body := .prim (.gainLife .controller (.const 1)) }] } }

private def caster : CardDef := {
  id := ⟨"Alluvion Hero"⟩, front := {
    name := "Alluvion Hero", types := [.hero], intellect := some 4, life := some 30 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def counter (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .energy)).getD 0

private def payBarrier (state : GameState) (caster : PlayerId) (source : ObjId) :
    Option GameState := do
  let effect := Effect.prim (.dealDamage .arcane (.seated payer) (.const 2))
  let (offered, _) ← (advance 64 { state with pending :=
    [.run caster source false [] [effect], .flushTriggers, .priority payer 0] } []).toOption
  let .chooseReplacement who .prevention [choice] true :: _ := offered.pending | none
  if who != payer then none else runActions offered [act (.pickReplacement (some choice))]

private def scenario : Option Bool := do
  let alluvion := UPR.UPR_166
  let staffCard := staff .staff "Alluvion Staff"
  let other := staff .club "Alternate weapon"
  let setup : GameState := {
    config := .ccDuel, cards := ⟨[alluvion, staffCard, other, caster]⟩,
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let board := ((setup.setLife payer 30).setLife opponent 30).setPool payer { resources := 5 }
  let (equipped, chest) ← placeCard board payer .chest alluvion
  let (equipped, wand) ← placeCard equipped payer .weapon staffCard
  let (equipped, club) ← placeCard equipped payer .weapon other
  let (equipped, wizard) ← placeCard equipped opponent .hero caster
  let charged := updateSingleObject equipped chest (·.addCounterVal .energy 4)
  let offered ← payBarrier charged opponent wizard
  let [trigger] := offered.pendingTriggers | none
  let stacked ← runActions offered [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let activation ← runActions stacked [act (.activateAbility chest 1)]
  let discount ← runActions activation passBoth
  let may ← runActions discount passBoth
  let accepted ← runActions may [act (.pickMay true)]
  let ready ← payBarrier accepted payer wizard
  let discounted := (activationPlan? ready payer wand 0 none).any (·.cost.resources == 0)
  let fullPrice := (activationPlan? ready payer club 0 none).any (·.cost.resources == 3)
  let (paid, _) ← (step 64 ready (act (.activateAbility club 0))).toOption
  let clubResolved ← runActions paid passBoth
  let staffUsed ← runActions clubResolved [act (.activateAbility wand 0)]
  return alluvion.wfBool && offered.lifeOf payer == 29 && counter offered chest == 4 &&
    counter discount chest == 2 && counter accepted chest == 3 &&
    ready.lifeOf payer == 28 && counter ready chest == 3 && ready.pendingTriggers.isEmpty &&
    discounted && fullPrice && (paid.poolOf payer).resources == 0 &&
    (activationPlan? clubResolved payer wand 0 none).any (·.cost.resources == 0) &&
    (activationPlan? staffUsed payer wand 0 none).isNone

#guard scenario == some true

end FabTest.UprAlluvionConstellas
