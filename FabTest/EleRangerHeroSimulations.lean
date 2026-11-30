module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Ranger heroes and bow activation limits -/

namespace FabTest.EleRangerHeroSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 3, actionPoints := 1 }

private def strike (name : String) (talents : List Talent := []) (arrow : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if arrow then [.attack, .arrow] else [.attack]
               power := some 3, defense := some 3, cost := some { actionPoints := 1 }
               supertypes := talents.map Supertype.talent } }

private def beginAttack (state : GameState) (id : ObjId) : Option GameState :=
  runActions state (⟨.player payer, .playCard id⟩ :: (passBoth ++ passBoth))

private def finishAttack (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

-- ELE031 and ELE032 reveal an arsenal card as an activation cost. Check both
-- talents independently, the identity of the hero chosen for a token, and
-- consumption of the next-attack grant even when the attack uses an arsenal card.
private def heroScenario (adult lightning ice selfTarget : Bool) : Option Bool := do
  let hero : CardDef :=
    { id := ⟨"simulation-reveal-arsenal-hero"⟩
      front := { name := "Test Ranger hero", types := [.hero],
                 subtypes := if adult then [] else [.young],
                 supertypes := [.class_ .ranger, .talent .elemental],
                 life := some (if adult then 40 else 20), intellect := some 4,
                 keywords := [.essence [.talent .ice, .talent .lightning]],
                 abilities := [.activated .action true { actionPoints := 1 }
                   [{ cost := .turnArsenalFaceUp }] none true { body := .nop }] } }
  let choice := if selfTarget then payer else opponent
  let frost : CardDef :=
    { id := ⟨"simulation-ranger-hero-frost"⟩
      front := { name := "Test hero frost aura", types := [.token], subtypes := [.aura] } }
  let card := strike "Test card showing one or more talents"
    ((if lightning then [.lightning] else []) ++ if ice then [.ice] else [])
  let probe := strike "Test later face-down arsenal card"
  let (withHero, source) ← placeCard (board [hero, frost, card, probe]) payer .hero hero
  let (withArsenal, hidden) ← placeCard withHero payer .arsenal card
  let faceDown := updateSingleObject withArsenal hidden (fun obj => { obj with faceDown := true })
  let (ready, hand) ← placeInHand faceDown payer probe
  let activate (id : ObjId) : Action := ⟨.player payer, .activateAbility source 0 (some id)⟩
  let (paid, events) ← (step 64 ready (activate hidden)).toOption
  let revealedCard ← events.findSome? fun
    | .revealed player id defId => if player == payer && id == hidden && defId == card.id then some id else none
    | _ => none
  let revealedFace ← paid.objectFace? revealedCard
  let effects := (if revealedFace.supertypes.contains (.talent .lightning) then
    [Effect.grant (.nextAttack .any) (.grantKeyword .goAgain) .thisTurn] else []) ++
    (if revealedFace.supertypes.contains (.talent .ice) then
      [.prim (.createToken (.seated choice) frost.id 1)] else [])
  let layer ← (paid.zone .stack).head?
  let info ← paid.layerMeta.get? layer.n
  let amended := { info with triggerEffect := some (.seqL effects) }
  let resolving := { paid with layerMeta := paid.layerMeta.insert layer.n amended }
  let state ← runActions resolving passBoth
  let defending ← beginAttack state hidden
  let link ← defending.combat.bind CombatChain.activeLink?
  let finished ← finishAttack defending
  let (withProbe, later) ← placeCard finished payer .arsenal probe
  let nextAction := { withProbe with phase := .actionPhase, combat := none, pending := [.priority payer 0] }
  let laterDown := (updateSingleObject nextAction later (fun obj => { obj with faceDown := true })).setPool
    payer { actionPoints := 1 }
  let nextTurn := { laterDown with turn := laterDown.turn + 1, activatedThisTurn := [] }
  let tokenCount := fun player => (state.zone (.player player .permanent)).length
  return (legalActions ready).contains (activate hidden) && !(legalActions ready).contains (activate hand) &&
    !(legalActions (ready.setPool payer {})).contains (activate hidden) &&
    (paid.obj? hidden).any (fun obj => !obj.faceDown) && (paid.poolOf payer).actionPoints == 0 &&
    (state.poolOf payer).actionPoints == 1 &&
    tokenCount choice == (if ice then 1 else 0) && tokenCount (if selfTarget then opponent else payer) == 0 &&
    link.playedFromArsenal && linkHasKeyword defending link .goAgain == lightning &&
    finished.activeEffects.isEmpty && (finished.poolOf payer).actionPoints == (if lightning then 1 else 0) &&
    !(legalActions laterDown).contains (activate later) && (legalActions nextTurn).contains (activate later)

#guard [true, false].all fun adult => [true, false].all fun lightning =>
  [true, false].all fun ice => [true, false].all fun selfTarget =>
    heroScenario adult lightning ice selfTarget == some true

private def bowFixture (voltaire : Bool) : CardDef :=
  let load : Ability := .activated .instant true { resources := 1 } [] none false
    { body := .prim (.putHandArsenal .controller { subtypes := [.arrow] } false) }
  { id := ⟨"simulation-one-or-two-bow-activations"⟩
    front := { name := "Test Ranger loading bow", types := [.weapon], subtypes := [.bow, .twoHanded],
               abilities := if voltaire then [load, load] else [load] } }

-- ELE033 and ELE034 test the price, optional arrow selection, an occupied
-- arsenal, the use limit, and the transfer of a mode to the selected card.
private def bowScenario (voltaire takeArrow keywordMode : Bool) : Option Bool := do
  let bow := bowFixture voltaire
  let arrow := strike "Test arrow to load" [] true
  let regular := strike "Test hand card excluded by bow filter"
  let (armed, source) ← placeCard (board [bow, arrow, regular]) payer .weapon bow
  let (withArrow, first) ← placeInHand armed payer arrow
  let (ready, nonArrow) ← placeInHand withArrow payer regular
  let activate (index : Nat) : Action := ⟨.player payer, .activateAbility source index none⟩
  let choice ← runActions ready (activate 0 :: passBoth)
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let selected ← runActions choice ((if takeArrow then [pick (some first)] else []) ++ [pick none])
  let arsenal := Zone.player payer .arsenal
  let (occupied, old) ← placeCard ready payer .arsenal regular
  let unchanged ← runActions occupied (activate 0 :: passBoth)
  let second ← if voltaire then do
    runActions selected (activate 1 :: (if takeArrow then passBoth else passBoth ++ [pick none]))
    else some selected
  let selectOK := (legalActions choice).contains (pick (some first)) &&
    !(legalActions choice).contains (pick (some nonArrow)) && selected.locate nonArrow == some (.player payer .hand)
  let costsOK := (selected.poolOf payer).resources == 2 && (selected.poolOf payer).actionPoints == 1 &&
    (second.poolOf payer).resources == (if voltaire then 1 else 2) &&
    !(legalActions second).contains (activate 0) && !(legalActions second).contains (activate 1) &&
    (unchanged.zone arsenal) == [old]
  if !takeArrow then return selectOK && costsOK && (second.zone arsenal).isEmpty else
    let loaded ← (second.zone arsenal).head?
    let keyword := if voltaire then KeywordInst.goAgain else .dominate
    let op := if keywordMode then EffectOp.grantKeyword keyword else .addPower 1
    let bonus : ContinuousEffect :=
      { id := second.nextTimestamp, source, controller := payer, target := .arsenalCard loaded
        op, duration := .thisTurn, timestamp := ⟨second.nextTimestamp⟩ }
    let modified := { second with
      nextTimestamp := second.nextTimestamp + 1, activeEffects := second.activeEffects ++ [bonus] }
    let attacking ← beginAttack modified loaded
    let link ← attacking.combat.bind CombatChain.activeLink?
    let expired := { second with turn := second.turn + 1, activeEffects := [] }
    let attackingAfterExpiry ← beginAttack expired loaded
    let laterLink ← attackingAfterExpiry.combat.bind CombatChain.activeLink?
    return selectOK && costsOK && (second.obj? loaded).any (fun obj => !obj.faceDown) &&
      linkAttackPower attacking link == (if keywordMode then 3 else 4) &&
      linkHasKeyword attacking link keyword == keywordMode &&
      linkAttackPower attackingAfterExpiry laterLink == 3 &&
      !linkHasKeyword attackingAfterExpiry laterLink keyword

#guard [true, false].all fun voltaire => [true, false].all fun takeArrow =>
  [true, false].all fun keywordMode => bowScenario voltaire takeArrow keywordMode == some true

end FabTest.EleRangerHeroSimulations
