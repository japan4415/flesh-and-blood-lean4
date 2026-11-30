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

-- ELE146 shares the escalating Channel requirement, but only Ice
-- material pays it. The surcharge remains while the aura is in the arena.
private def frigid : Option Bool := do
  let aura : CardDef :=
    { id := ⟨"simulation-ice-channel-payment-source"⟩
      front := { name := "Test Ice Channel aura", types := [.action], subtypes := [.aura],
                 supertypes := [.talent .ice], defense := some 3,
                 keywords := [.channel (.talent .ice), .goAgain],
                 cost := some { resources := 2, actionPoints := 1 },
                 abilities := [.triggered .onStartOfEndPhase false none none
                   { body := .prim (.addCounter .self_ flow (.const 1)) }] } }
  let instant : CardDef :=
    { id := ⟨"simulation-ice-channel-taxed-card"⟩
      front := { name := "Test instant paid during Channel", types := [.instant], cost := some { resources := 1 } } }
  let weapon : CardDef :=
    { id := ⟨"simulation-ice-channel-weapon"⟩
      front := { name := "Test weapon affected by Channel", types := [.weapon], subtypes := [.oneHanded],
                 power := some 2, abilities := [.activated .action true { resources := 1 } [] none false
                   { body := .prim .weaponAttack }] } }
  let ice := pitchMaterial "Test Ice available to the aura" .ice
  let unrelated := pitchMaterial "Test Earth in the same pitch zone" .earth
  let (held, id) ← placeInHand (board [aura, instant, weapon, ice, unrelated]) payer aura
  let (withIce, first) ← placeCard held payer .pitch ice
  let (withOther, wrong) ← placeCard withIce payer .pitch unrelated
  let (armed, blade) ← placeCard withOther opponent .weapon weapon
  let (ready, response) ← placeInHand armed opponent instant
  let entered ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let [source] ← some (entered.zone (.player payer .permanent)) | none
  let tax : ContinuousEffect :=
    { id := entered.nextTimestamp, source, controller := payer, target := .player opponent,
      op := .addCostRes 1, duration := .whileSourceInArena, timestamp := ⟨entered.nextTimestamp⟩ }
  let openAura := { entered with activeEffects := [tax], nextTimestamp := entered.nextTimestamp + 1 }
  let (kept, firstFlow, firstFiltered) ← channel openAura source .ice true
  let (afterPitch, _) ← moveObj kept wrong (.player payer .deck) .bottom true
  let reply (state : GameState) : GameState :=
    let turn := { state with
      turn := state.turn + 1, active := some opponent, phase := .actionPhase, pending := [.priority opponent 0] }
    turn.setPool opponent { actionPoints := 1, resources := 3 }
  let before := reply afterPitch.finishTurnEffects
  let announced ← runActions before [⟨.player opponent, .playCard response⟩]
  let armed ← runActions before [⟨.player opponent, .attackWeapon blade⟩]
  let ownTurn := { afterPitch with turn := afterPitch.turn + 2, active := some payer, phase := .actionPhase }
  let (withIce, _) ← placeCard ownTurn payer .pitch ice
  let (withWrong, _) ← placeCard withIce payer .pitch unrelated
  let (lost, secondFlow, secondFiltered) ← channel withWrong source .ice true
  let after := reply lost
  let cheapCard ← runActions after [⟨.player opponent, .playCard response⟩]
  let cheapWeapon ← runActions after [⟨.player opponent, .attackWeapon blade⟩]
  return firstFlow == 1 && secondFlow == 2 && firstFiltered && secondFiltered && kept.locate first == none &&
    (kept.zone (.player payer .pitch)) == [wrong] &&
    paymentResourceSurcharge before opponent == 1 && paymentResourceSurcharge before payer == 0 &&
    (announced.poolOf opponent).resources == 1 && (armed.poolOf opponent).resources == 1 &&
    (lost.locate source).isNone && paymentResourceSurcharge after opponent == 0 &&
    (cheapCard.poolOf opponent).resources == 2 && (cheapWeapon.poolOf opponent).resources == 2

#guard frigid == some true

-- ELE175 offers payment for either kind of action card, resumes the
-- played layer, and needs Lightning material to stay in the arena.
private def steppe (attackCard printed accept : Bool) : Option Bool := do
  let aura : CardDef :=
    { id := ⟨"simulation-lightning-channel-action-go-again"⟩
      front := { name := "Test action-granting Lightning Channel aura", types := [.action], subtypes := [.aura],
                 supertypes := [.talent .lightning], defense := some 3,
                 keywords := [.channel (.talent .lightning), .goAgain],
                 cost := some { resources := 1, actionPoints := 1 },
                 abilities := [.triggered .onStartOfEndPhase false none none
                   { body := .prim (.addCounter .self_ flow (.const 1)) },
                   .triggered (.onPlayCard { types := [.action] }) false none none { body := .may .nop .nop }] } }
  let probe : CardDef :=
    { id := ⟨"simulation-lightning-channel-qualifying-action"⟩
      front := { name := "Test action paid while Channel is live", types := [.action],
                 subtypes := if attackCard then [.attack] else [], power := if attackCard then some 2 else none,
                 keywords := if printed then [.goAgain] else [], cost := some { actionPoints := 1 } } }
  let quick : CardDef :=
    { id := ⟨"simulation-lightning-channel-excluded-instant"⟩
      front := { name := "Test instant excluded from Channel", types := [.instant], cost := some {} } }
  let correct := pitchMaterial "Test Lightning material for Channel" .lightning
  let wrong := pitchMaterial "Test Elemental without Lightning" .elemental
  let (holding, id) ← placeInHand (board [aura, probe, quick, correct, wrong]) payer aura
  let (withProbe, card) ← placeInHand holding payer probe
  let (withQuick, instant) ← placeInHand withProbe payer quick
  let (withCorrect, paidPitch) ← placeCard withQuick payer .pitch correct
  let (ready, leftover) ← placeCard withCorrect payer .pitch wrong
  let started ← runActions ready (⟨.player payer, .playCard id⟩ :: passBoth)
  let [source] ← some (started.zone (.player payer .permanent)) | none
  let quickPaid ← runActions started [⟨.player payer, .playCard instant⟩]
  let observed ← runActions quickPaid passBoth
  let paid ← runActions observed [⟨.player payer, .playCard card⟩]
  let layer ← (paid.zone .stack).head?
  let [trigger] ← some paid.pendingTriggers | none
  let deciding ← runActions paid ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let chosen ← runActions deciding [⟨.player payer, .pickMay accept⟩]
  let funded ← if accept then spendAssetCost chosen payer { resources := 1 } else some chosen
  let info ← funded.layerMeta.get? layer.n
  let grant := if attackCard then { info with attackKeywords := [.goAgain] } else { info with goAgain := true }
  let staged := if accept then { funded with layerMeta := funded.layerMeta.insert layer.n grant } else funded
  let ended ← if attackCard then do
    let defending ← runActions staged (passBoth ++ passBoth)
    runActions defending (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))
    else runActions staged passBoth
  let (kept, n1, filterOK) ← channel ended source .lightning true
  let following := { kept with turn := kept.turn + 2 }
  let (lost, n2, _) ← channel following source .lightning true
  return quickPaid.pendingTriggers.isEmpty && (funded.poolOf payer).resources == (if accept then 2 else 3) &&
    (ended.poolOf payer).actionPoints == (if accept || printed then 1 else 0) &&
    n1 == 1 && n2 == 2 && filterOK && kept.locate paidPitch == none &&
    kept.locate leftover == some (.player payer .pitch) &&
    kept.locate source == some (.player payer .permanent) && lost.locate source == none

#guard [true, false].all fun attack => [true, false].all fun printed =>
  [true, false].all fun accept => steppe attack printed accept == some true

end FabTest.EleChannelSimulations
