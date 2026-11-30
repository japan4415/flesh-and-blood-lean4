module

import FabTest.CruSimulationFixtures
import FabCards.ThroughEle
meta import FabTest.CruSimulationFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Earth attacks and their origin-sensitive rules -/

namespace FabTest.EleEarthAttackSimulations

open Fab FabTest.CruSimulationFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 1 }

private def attack (name : String) (power : Int) (cost pitch : Nat) (defense : Int) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense,
               pitch := some pitch, cost := some { resources := cost, actionPoints := 1 },
               supertypes := [.talent .earth] } }

private def play (obj : ObjId) : Action := ⟨.player payer, .playCard obj⟩

private def deal (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

-- ELE119–ELE121 and ELE134–ELE136 compare a hand play with an arsenal
-- play. Returning at chain closure and gaining power are separate effects.
private def origin (power : Int) (pitch : Nat) (evergreen fromArsenal : Bool) : Option Bool := do
  let cost := if evergreen then 3 else 2
  let base := attack "Test Earth attack with origin-dependent effect" power cost pitch 2
  let effect : EffectDef :=
    { body := .ifThen .playedFromArsenal (.grant .self_ (.addPower (.const 1)) .thisChainLink) .nop }
  let card := { base with front := { base.front with playEffect := if evergreen then none else some effect } }
  let marker := attack "Test deck position marker" 2 0 0 2
  let (deck, top) ← placeCard (board [card, marker]) payer .deck marker
  let zone := if fromArsenal then ZoneKind.arsenal else .hand
  let (ready, source) ← placeCard deck payer zone card
  let paid ← runActions ready [play source]
  let defending ← runActions paid (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let physical ← link.attack
  let dealt ← deal defending
  let walking ← runActions dealt (passBoth ++ [⟨.player payer, .pass⟩])
  let (closing, events) ← applyFrame walking ⟨.player opponent, .pass⟩
  let returning := evergreen && link.playedFromArsenal
  let readyToClose := if returning then
    { closing with pending := .run payer physical false [] [.prim (.moveCard .self_ .deck .bottom true)] :: closing.pending }
    else closing
  let (anchored, es) ← (advance 64 readyToClose events).toOption
  let graveTransit := es.any fun
    | .moved old _ .combatChain (.player owner .graveyard) => old == physical && owner == payer
    | _ => false
  let bonus := if !evergreen && fromArsenal then 1 else 0
  let laterDeck := anchored.zone (.player payer .deck)
  return (paid.poolOf payer).resources == 4 - cost && link.playedFromArsenal == fromArsenal &&
    linkAttackPower defending link == (power + bonus).toNat && dealt.lifeOf opponent == 30 - power - bonus &&
    dealt.locate physical == some .combatChain && graveTransit == !returning && laterDeck.head? == some top &&
    laterDeck.length == (if returning then 2 else 1) &&
    (anchored.zone (.player payer .graveyard)).length == (if returning then 0 else 1)

#guard [(7, 1), (6, 2), (5, 3)].all fun (power, pitch) =>
  [true, false].all fun arsenal => origin power pitch true arsenal == some true
#guard [(6, 1), (5, 2), (4, 3)].all fun (power, pitch) =>
  [true, false].all fun arsenal => origin power pitch false arsenal == some true

-- ELE128–ELE130 use all three printed values in the ordinary pitch,
-- payment, defense, and damage paths.
private def vanilla (id : CardId) (power : Int) (pitch : Nat) : Option Bool := do
  let card ← FabCards.throughEleDB.find? id
  let bank := (board [card]).setPool payer { resources := 3 - pitch, actionPoints := 1 }
  let (withAttack, source) ← placeInHand bank payer card
  let (withPitch, resource) ← placeInHand withAttack payer card
  let (ready, blocker) ← placeInHand withPitch opponent card
  let paying ← runActions ready [play source]
  let (paid, es) ← (step 64 paying ⟨.player payer, .pitchCard resource⟩).toOption
  let declaring ← runActions paid (passBoth ++ passBoth)
  let defending ← runActions declaring [⟨.player opponent, .defendCard blocker⟩]
  let link ← defending.combat.bind CombatChain.activeLink?
  let dealt ← deal defending
  let [newId] ← some (paid.zone (.player payer .pitch)) | none
  return es.contains (.pitched payer newId pitch 0) && (paid.poolOf payer).resources == 0 &&
    linkAttackPower defending link == power.toNat && linkTotalDefense defending link == 3 &&
    dealt.lifeOf opponent == 33 - power

#guard [(⟨"ELE_128_R"⟩, 7, 1), (⟨"ELE_129_Y"⟩, 6, 2), (⟨"ELE_130_B"⟩, 5, 3)].all
  fun (id, power, pitch) => vanilla id power pitch == some true

-- ELE131–ELE133 put an arsenal card on the bottom before the draw.
-- Declining or having no arsenal card leaves the deck intact.
private def breakGround (power : Int) (pitch : Nat) (emptyDeck present accept : Bool) : Option Bool := do
  let base := attack "Test Earth attack with an optional draw" power 3 pitch 2
  let cost : Effect := .prim (.putArsenalOnDeckBottom .controller)
  let body := Effect.ifThen (.zoneEmpty .controller .arsenal) .nop
    (.may cost (.prim (.draw .controller (.const 1))))
  let card := { base with front := { base.front with abilities := [.triggered .onAttack false none none { body }] } }
  let marker := attack "Test card put on bottom" 2 0 0 2
  let prior := attack "Test preexisting card drawn first" 2 0 0 2
  let (holding, id) ← placeInHand (board [card, marker, prior]) payer card
  let (ready, stored) ← if present then do
      let (state, selected) ← placeCard holding payer .arsenal marker
      some (state, some selected)
    else some (holding, none)
  let withDeck ← if emptyDeck then some ready else (placeCard ready payer .deck prior).map Prod.fst
  let stocked := stored.elim withDeck (fun id => updateSingleObject withDeck id (fun obj => { obj with faceDown := true }))
  let announced ← runActions stocked (play id :: passBoth)
  let [trigger] ← some announced.pendingTriggers | none
  let choice ← runActions announced ([⟨.player payer, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)
  let resolved ← if present then runActions choice [⟨.player payer, .pickMay accept⟩] else some choice
  let defending ← runActions resolved passBoth
  let damage ← deal defending
  let got := present && accept
  let names (state : GameState) (zone : ZoneKind) :=
    (state.zone (.player payer zone)).filterMap state.cardDefOf? |>.map (·.id)
  return (resolved.poolOf payer).resources == 1 && damage.lifeOf opponent == 30 - power &&
    names resolved .hand == (if got then [if emptyDeck then marker.id else prior.id] else []) &&
    names resolved .arsenal == (if present && !accept then [marker.id] else []) &&
    names resolved .deck == (if emptyDeck then [] else [if got then marker.id else prior.id])

#guard [(7, 1), (6, 2), (5, 3)].all fun (power, pitch) =>
  [true, false].all fun empty => [true, false].all fun present => [true, false].all fun accept =>
    breakGround power pitch empty present accept == some true

end FabTest.EleEarthAttackSimulations
