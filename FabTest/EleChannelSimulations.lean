module

import FabTest.CruSimulationFixtures
meta import FabTest.CruSimulationFixtures

/-! # Tales of Aria Channel maintenance -/

namespace FabTest.EleChannelSimulations

open Fab FabTest.CruSimulationFixtures

private def flow : CounterKind := .named "flow"

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def pitchMaterial (name : String) (tag : Talent) : CardDef :=
  { id := ⟨name⟩, front := { name, types := [.action], supertypes := [.talent tag], pitch := some 3 } }

private def channel (state : GameState) (source : ObjId) (talent : Talent) (maintain : Bool) :
    Option (GameState × Nat × Bool) := do
  let endPhase := beginEndPhase state payer []
  let [trigger] ← some endPhase.pendingTriggers | none
  let shortened := { endPhase with pending := [.flushTriggers, .resolveStack] }
  let (ready, _) ← (advance 64 shortened []).toOption
  let bumped ← runActions ready [⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩]
  let current ← (bumped.obj? source).map (·.counterCount flow)
  let pitch := Zone.player payer .pitch
  let candidates := (bumped.zone pitch).filter fun id =>
    (bumped.objectFace? id).any (fun card => card.supertypes.contains (.talent talent))
  let search : DeckSearchChoice :=
    { destination := pitch, reveal := false, mayFail := true, shuffleAfter := false, searchesDeck := false }
  let staged := { bumped with pending := [.chooseShuffleCards payer current candidates [] false (some search)] }
  let canMaintain := current <= candidates.length
  let selected := if maintain && canMaintain then candidates.take current else []
  let pick (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let choosing ← runActions staged (selected.map fun id => pick (some id))
  let secured ← runActions choosing [pick none]
  let remaining := if selected.length == current then selected.map (fun id =>
    Effect.prim (.moveCard (.declared id) .deck .bottom true)) else [.prim (.destroy .self_)]
  let work := Frame.run payer source false [] remaining
  let (result, _) ← (advance 64 { secured with pending := [work] } []).toOption
  let excluded := (bumped.zone pitch).filter fun id => !candidates.contains id
  return (result, current, excluded.all (fun id => !(legalActions staged).contains (pick (some id))))

-- ELE117 pays for one Earth card at its first owner's end phase and two
-- at the second. The attack bonus persists only while the aura survives.
private def heroic (enough keep : Bool) : Option Bool := do
  let aura : CardDef :=
    { id := ⟨"simulation-escalating-earth-channel-aura"⟩
      front := { name := "Test Earth Channel aura", types := [.action], subtypes := [.aura],
                 supertypes := [.talent .earth], defense := some 3,
                 keywords := [.channel (.talent .earth), .goAgain],
                 cost := some { resources := 3, actionPoints := 1 },
                 abilities := [.triggered .onStartOfEndPhase false none none
                   { body := .prim (.addCounter .self_ flow (.const 1)) }] } }
  let attack : CardDef :=
    { id := ⟨"simulation-earth-channel-supported-attack"⟩
      front := { name := "Test attack action with arena bonus", types := [.action], subtypes := [.attack],
                 power := some 2, cost := some { actionPoints := 1 } } }
  let qualified := pitchMaterial "Test Earth pitch" .earth
  let wrong := pitchMaterial "Test Elemental pitch without Earth" .elemental
  let base := pitchMaterial "Test top card of the deck" .ice
  let (holding, id) ← placeInHand (board [aura, attack, qualified, wrong, base]) payer aura
  let (withDraw, top) ← placeCard holding payer .deck base
  let (withFirst, first) ← placeCard withDraw payer .pitch qualified
  let (ready, invalid) ← placeCard withFirst payer .pitch wrong
  let before ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let [source] ← some (before.zone (.player payer .permanent)) | none
  let (firstEnd, n1, firstFilter) ← channel before source .earth true
  let (clean, _) ← moveObj firstEnd invalid (.player payer .deck) .bottom true
  let newTurn := { clean with turn := clean.turn + 2, phase := .actionPhase, pending := [.priority payer 0] }
  let future := newTurn.setPool payer { actionPoints := 1 }
  let (withSecond, _) ← placeCard future payer .pitch qualified
  let (withLast, _) ← placeCard withSecond payer .pitch (if enough then qualified else wrong)
  let (secondEnd, n2, secondFilter) ← channel withLast source .earth keep
  let survives := enough && keep
  let attackIn (state : GameState) : Option Nat := do
    let actionState := { state with phase := .actionPhase, pending := [.priority payer 0] }
    let (held, src) ← placeInHand actionState payer attack
    let prepared := if held.locate source == some (.player payer .permanent) then
        applyChainLinkMod held payer source [] (.allMatching .controller .attackAction) (.addPower (.const 3)) .thisTurn
      else held
    let defending ← runActions prepared (⟨.player payer, .playCard src⟩ :: (passBoth ++ passBoth))
    let link ← defending.combat.bind CombatChain.activeLink?
    return linkAttackPower defending link
  let firstPower ← attackIn before
  let nextPower ← attackIn secondEnd
  return (before.poolOf payer).resources == 1 && (before.poolOf payer).actionPoints == 1 &&
    n1 == 1 && n2 == 2 && firstFilter && secondFilter &&
    firstEnd.locate first == none && firstEnd.locate top == some (.player payer .deck) &&
    firstEnd.zone (.player payer .pitch) == [invalid] &&
    (secondEnd.zone (.player payer .pitch)).length == (if survives then 0 else 2) &&
    (secondEnd.locate source).isSome == survives &&
    firstPower == 5 && nextPower == (if survives then 5 else 2)

#guard [true, false].all fun enough => [true, false].all fun pay => heroic enough pay == some true

end FabTest.EleChannelSimulations
