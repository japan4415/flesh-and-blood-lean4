module

import FabCards.UPR
import FabTest.CruSimulationFixtures
meta import FabCards.UPR
meta import FabTest.CruSimulationFixtures

namespace FabTest.DragonControlRules

open Fab FabCards FabTest.CruSimulationFixtures

private def kyloria := UPR.UPR_011_R
private def themai := UPR.UPR_015_R
private def ash := UPR.UPR_043
private def sandikai := UPR.UPR_003

private def item : CardDef :=
  { id := ⟨"fixture-kyloria-item"⟩
    front := { name := "Fixture item", types := [.action], subtypes := [.item] } }

private def potion : CardDef :=
  { id := ⟨"fixture-kyloria-potion"⟩
    front := { name := "Fixture potion", types := [.action], subtypes := [.item]
               abilities := [.activated .instant false {} [] none false { body := .prim (.gainAP .controller (.const 1)) }] } }

private def instant : CardDef :=
  { id := ⟨"fixture-themai-instant"⟩
    front := { name := "Fixture instant", types := [.instant], cost := some {}
               playEffect := some { body := .prim (.gainAP .controller (.const 1)) } } }

private def block : CardDef :=
  { id := ⟨"fixture-themai-block"⟩
    front := { name := "Fixture block", types := [.block], defense := some 1 } }

private def reaction : CardDef :=
  { id := ⟨"fixture-themai-reaction"⟩
    front := { name := "Fixture reaction", types := [.defenseReaction], cost := some {}
               defense := some 2 } }

private def initial : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[kyloria, themai, ash, sandikai, item, potion, instant, block, reaction]⟩
    active := some payer, turnOrder := [payer, opponent], turn := 6, phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 6 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def declare (s : GameState) (invocation : CardDef) : Option GameState := do
  let (equipped, _) ← placeCard s payer .weapon sandikai
  let ready := createTokens equipped payer ash.id 1
  let [material] := ready.zone (.player payer .permanent) | none
  let (held, card) ← placeInHand ready payer invocation
  runActions held [act (.playCard card), act (.pickObjectTarget material)]

private def remove (s : GameState) (id : ObjId) : Option GameState :=
  ((advance 64 { s with pending := .run payer id false [] [.prim (.destroy (.declared id))] :: s.pending } []).toOption).map Prod.fst

private def steal (removeBeforeResolution : Bool) : Option Bool := do
  let (s, top) ← placeCard initial payer .deck instant
  let (s, first) ← placeCard s opponent .permanent item
  let (s, second) ← placeCard s opponent .permanent potion
  let declared ← declare s kyloria
  let ready ← runActions declared passBoth
  let [dragon] := ready.zone (.player payer .permanent) | none
  let opened ← runActions ready (act (.activateAbility dragon 1) :: passBoth ++ passBoth)
  let hit ← runActions opened (other .defendDone :: passBoth ++ passBoth)
  let ready ← if removeBeforeResolution then
    let s ← remove hit first
    remove s second
    else some hit
  let choosing ← resolveSingleTrigger ready
  let options := (legalActions choosing).filter fun action =>
    match action.kind with
    | .pickMode _ => true
    | _ => false
  let done ← if removeBeforeResolution then some choosing
    else runActions choosing [act (.pickMode 0)]
  let gained := (done.zone (.player payer .permanent)).find? (fun id => id != dragon)
  return kyloria.front.wfBool && kyloria.back.any (·.wfBool) &&
    hit.lifeOf opponent == 36 &&
    options.length == (if removeBeforeResolution then 0 else 2) &&
    if removeBeforeResolution then
      gained.isNone && (done.zone (.player payer .deck)).isEmpty &&
        (done.zone (.player payer .hand)).any (fun id => (done.cardDefOf? id).any (·.id == instant.id))
    else
      done.zone (.player payer .deck) == [top] &&
        gained.any (fun id => (done.cardDefOf? id).any (·.id == potion.id) &&
          (done.obj? id).any (fun obj => obj.owner == opponent && obj.controller == payer))

#guard [false, true].all fun destroy => steal destroy == some true

private def restrictOpponents : Option Bool := do
  let (s, flask) ← placeCard initial opponent .permanent potion
  let (s, spell) ← placeInHand s opponent instant
  let (s, response) ← placeInHand s opponent reaction
  let (s, blocker) ← placeInHand s opponent block
  let played ← declare s themai
  let responding ← runActions played [act .pass]
  let ready ← runActions responding [other .pass]
  let [dragon] := ready.zone (.player payer .permanent) | none
  let blocked ← runActions ready [act .pass]
  let spellAction := other (.playCard spell)
  let activation := other (.activateAbility flask 0)
  let choices := legalActions blocked
  let removed ← remove blocked dragon
  let offTurn := { blocked with active := some opponent }
  let opened ← runActions ready (act (.activateAbility dragon 1) :: passBoth ++ passBoth)
  let defended ← runActions opened [other (.defendCard blocker), other .defendDone]
  return themai.front.wfBool && themai.back.any (·.wfBool) &&
    [spellAction, activation].all (legalActions responding).contains &&
    [spellAction, activation].all (fun action =>
      !choices.contains action && !(step 64 blocked action).isOk &&
        (legalActions removed).contains action && (legalActions offTurn).contains action) &&
    (legalActions opened).contains (other (.defendCard blocker)) &&
    !(legalActions defended).contains (other (.playCard response)) &&
    !canPlayCard defended opponent response

#guard restrictOpponents == some true

end FabTest.DragonControlRules
