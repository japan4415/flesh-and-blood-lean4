module

import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.HighSeasAttackAndActions

open Fab FabCards FabTest.CruSimulationFixtures

private def plain := WTR.WTR_203_R
private def gold := DYN.DYN_243
private def cog := SEA.SEA_042
private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def colored (color : ColorStrip) (pitch : Nat) : CardDef := {
  plain with
  id := ⟨"Fixture color " ++ toString pitch⟩
  front := { plain.front with color := some color, pitch := some pitch } }

private def hero : CardDef :=
  { id := ⟨"Fixture hero"⟩
    front := { name := "Fixture hero", types := [.hero], life := some 24, intellect := some 4 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨plain :: hero :: gold :: cog :: cards⟩,
    turn := 5, phase := .actionPhase, active := some payer,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 24).setLife opponent 24).setPool payer { actionPoints := 3, resources := 9 }

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, hand) ← placeInHand s payer card
  runActions s (act (.playCard hand) :: passBoth)

private def blunderbuss (charge : Bool) : Option Bool := do
  let weapon := SEA.SEA_006
  let (s, gun) ← placeCard (board [weapon]) payer .weapon weapon
  let (s, payment) ← addObject s (.player payer .permanent)
    { kind := .token cog.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let ready ← if charge then runActions s (act (.activateAbility gun 1 (some payment)) :: passBoth) else some s
  let attacked ← runActions ready (act (.attackWeapon gun) :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  return linkHasKeyword attacked link .goAgain == charge &&
    (attacked.obj? gun).any (·.tapped) && (attacked.obj? payment).any (·.tapped == charge) &&
    !(attacked.activeEffects.any (·.target == .nextWeaponAttack gun))

#guard [true, false].all fun charge => blunderbuss charge == some true

private def machine (accept : Bool) : Option Bool := do
  let card := SEA.SEA_013_R
  let (s, first) ← placeCard (board [card]) payer .deck plain
  let entry ← cast s card
  let making ← runActions entry [act (.pickMode 0)]
  let finished ← runActions making [act (.pickMode (if accept then 1 else 0))]
  let deck := finished.zone (.player payer .deck)
  return controlledPermanentCount finished payer cog.id == 2 && deck.head? == some first &&
    (deck.getLast?.bind finished.cardDefOf?).any (·.id == card.id) == accept &&
    (finished.zone (.player payer .graveyard)).any (fun id => (finished.cardDefOf? id).any (·.id == card.id)) == !accept

#guard [true, false].all fun accept => machine accept == some true

private def marlin (high : Bool) : Option Bool := do
  let card := SEA.SEA_136_Y
  let blue := colored .blue 3
  let (s, _) ← placeCard (board [card, blue]) payer .pitch blue
  let s ← if high then (placeCard s payer .pitch blue).map Prod.fst else some s
  let (s, tail) ← placeCard s opponent .deck plain
  let (s, first) ← placeCard s opponent .deck blue
  let attacking ← cast s card
  let link ← attacking.combat.bind CombatChain.activeLink?
  let defending ← runActions attacking passBoth
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let done ← resolveSingleTrigger hit
  return linkHasKeyword attacking link .overpower == high &&
    linkAttackPower attacking link == card.front.power.getD 0 + (if high then 1 else 0) &&
    done.zone (.player opponent .deck) == [tail] && done.locate first == none &&
    (done.zone (.player opponent .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == blue.id))

#guard [true, false].all fun high => marlin high == some true

private def exchange (discard : Option CardDef) : Option Bool := do
  let card := SEA.SEA_145_B
  let (s, _) ← placeCard (board (card :: discard.toList)) payer .deck plain
  let (s, selected) ← match discard with
    | none => some (s, none)
    | some card => (placeInHand s payer card).map (fun (state, id) => (state, some id))
  let choosing ← cast s card
  let done ← match selected with
    | none => some choosing
    | some id => runActions choosing [act (.pickDiscardCard id)]
  return (done.zone (.player payer .hand)).length == 1 &&
    controlledPermanentCount done payer gold.id == (if discard.any (·.front.color == some .yellow) then 1 else 0)

#guard [none, some (colored .yellow 2), some (colored .blue 3)].all fun discard => exchange discard == some true

private def caution (card : CardDef) : Option Bool := do
  let spell := SEA.SEA_150_B
  let (s, top) ← placeCard (board [spell, card]) payer .deck card
  let (s, hand) ← placeInHand s payer spell
  let committing ← runActions s (act (.playCard hand) :: [act .pass])
  let (finished, events) ← (step 64 committing (defend .pass)).toOption
  let amount := card.front.pitch.getD 0
  return finished.zone (.player payer .deck) == [top] &&
    events.contains (.revealed payer top card.id) &&
    finished.activeReplacements.any (fun effect =>
      effect.controller == payer && effect.action == .fixedPrevent amount none)

#guard [(colored .red 1), (colored .yellow 2), (colored .blue 3)].all fun card => caution card == some true

private def blow (lower : Bool) : Option Bool := do
  let card := SEA.SEA_216_R
  let s := (board [card]).setLife payer (if lower then 23 else 24)
  let (s, ownHero) ← placeCard s payer .hero hero
  let (s, _) ← placeCard s opponent .hero hero
  let (s, hand) ← placeInHand s payer card
  let announced ← runActions s [act (.playCard hand)]
  let prepared ← if lower then resolveSingleTrigger announced else some announced
  let ready ← runActions prepared passBoth
  let link ← ready.combat.bind CombatChain.activeLink?
  let defending ← runActions ready passBoth
  let hit ← runActions defending (defend .defendDone :: passBoth ++ passBoth)
  let [trigger] := hit.pendingTriggers | none
  let finished ← runActions hit ([act (.pickTriggerStart payer),
    act (.pickTrigger trigger.id none (some ownHero))] ++ passBoth)
  return linkHasKeyword ready link .goAgain == lower && finished.lifeOf payer == (if lower then 22 else 23)

#guard [true, false].all fun lower => blow lower == some true

end FabTest.HighSeasAttackAndActions
