module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.PenTargetsAndCopies

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"PEN living target fixture hero"⟩
  front := {
    name := "PEN fixture Mystic hero", types := [.hero], supertypes := [.talent .mystic]
    life := some 40, intellect := some 4 } }

private def sigil : CardDef := {
  id := ⟨"PEN living target fixture sigil"⟩
  front := { name := "Sigil of Testing", types := [.action], subtypes := [.aura] } }

private def ally : CardDef := {
  id := ⟨"PEN living target fixture ally"⟩
  front := { name := "PEN fixture Ally", types := [.action], subtypes := [.ally], life := some 5 } }

private def deckAttack (power : Int) : CardDef := {
  id := ⟨"PEN fixture attack " ++ toString power⟩
  front := {
    name := "Test attack " ++ toString power, types := [.action], subtypes := [.attack]
    power := some power, defense := some 3, cost := some { actionPoints := 1 } } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero :: cards⟩, turn := 5, active := some payer
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 5, actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def attackFixture (s : GameState) (card : CardDef) : Option (GameState × ObjId) :=
  addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ card.id, owner := payer, controller := payer, timestamp := ⟨s.nextId⟩ }

private def linkFixture (s : GameState) (attack : ObjId) : ChainLink := {
  linkId := ⟨20⟩, attacker := payer, defender := opponent, attack := some attack
  attackLki := captureLki s attack payer }

private def addDefender (s : GameState) (card : CardDef) : Option (GameState × ObjId) :=
  addObject s .combatChain {
    kind := .card ⟨s.nextId⟩ card.id, owner := opponent, controller := opponent, timestamp := ⟨s.nextId⟩ }

private def glyph (removeAlly : Bool) : Option Bool := do
  let card := PEN.PEN_111_Y
  let (s, _) ← placeCard (board [card, sigil, ally]) payer .hero hero
  let (s, theirHero) ← placeCard s opponent .hero hero
  let (s, _) ← placeCard s opponent .permanent sigil
  let (s, allyId) ← placeCard s opponent .permanent ally
  let (s, held) ← placeInHand s payer card
  let without ← runActions s [act (.playCard held)]
  let (s, _) ← placeCard s payer .permanent sigil
  let (s, _) ← placeCard s payer .permanent sigil
  let offered ← runActions s [act (.playCard held)]
  let .chooseShuffleCards chooser 2 candidates [] false (some selection) :: _ ← some offered.pending | none
  let paid ← runActions offered [act (.pickShuffleCard (some theirHero)), act (.pickShuffleCard (some allyId)),
    act (.pickShuffleCard none)]
  let ready := if removeAlly then (destroyManyObjs paid [allyId]).1 else paid
  let done ← runActions ready passBoth
  return card.wfBool && !(without.pending.any (fun frame => match frame with
      | .chooseShuffleCards .. => true | _ => false)) &&
    chooser == payer && candidates.contains theirHero && candidates.contains allyId &&
    selection.declarePlayTargets.any (·.zone == .livingArena) &&
    done.lifeOf opponent == 37 &&
    (if removeAlly then (done.obj? allyId).isNone else (done.obj? allyId).any (·.life == some 2))

private def lunar (phantasm : Bool) : Option Bool := do
  let card := PEN.PEN_127_R
  let highCard := deckAttack 6
  let highCard := { highCard with front := { highCard.front with
    keywords := if phantasm then [.phantasm] else [] } }
  let (s, source) ← attackFixture (board [card, highCard, deckAttack 5]) card
  let (s, high) ← addDefender s highCard
  let (s, low) ← addDefender s (deckAttack 5)
  let link := { linkFixture s source with defending := [high, low] }
  let s := { s with
    combat := some { step := .reaction, links := [link] }
    pending := [.flushTriggers, .priority payer 0] }
  let triggers := attackDefendedTriggers s [high, low]
  let triggered := queueCardTriggers s triggers
  let removed := if phantasm then triggered else (destroyManyObjs triggered [high]).1
  let (announced, _) ← (advance 32 removed []).toOption
  let done ← resolveSingleTrigger announced
  let copied := (done.characteristics source).any (fun chars => chars.name == highCard.front.name &&
    chars.basePower == some 6 && !chars.keywords.contains .goAgain)
  return card.wfBool && triggers.length == 1 && copied &&
    done.pendingTriggers.any (·.effect == .prim (.reactionPhantasm source)) == phantasm

private def chi : CardDef := {
  id := ⟨"PEN fixture Chi"⟩
  front := { name := "Inner Chi", types := [.resource], pitch := some 3, color := some .blue } }

private def mist (chooseChi : Bool) : Option Bool := do
  let card := PEN.PEN_143_R
  let (s, _) ← placeCard (board [card, chi, deckAttack 4, EVR.EVR_195]) opponent .hero hero
  let (s, attack) ← attackFixture s card
  let (s, chiId) ← placeCard s opponent .deck chi
  let (s, plain) ← placeCard s opponent .deck (deckAttack 4)
  let link := { linkFixture s attack with hit := true, damageDealt := 4 }
  let s := { s with combat := some { step := .damage, links := [link] } }
  let [trigger] := attackDamageTriggers s link | none
  let (choosing, _) ← (advance 64 { s with
    pending := [.run payer attack false [] [trigger.effect], .flushTriggers, .priority payer 0] } []).toOption
  let .chooseShuffleCards chooser 1 candidates [] false (some search) :: _ ← some choosing.pending | none
  let actions := (if chooseChi then [act (.pickShuffleCard (some chiId))] else []) ++
    [act (.pickShuffleCard none)]
  let paid ← runActions choosing actions
  let .chanceShuffle deck :: _ ← some paid.pending | none
  let shuffled ← runActions paid [⟨.chance, .shuffleOrder ((paid.zone deck).reverse)⟩]
  let finished ← if chooseChi then resolveSingleTrigger shuffled else some shuffled
  return card.wfBool && chooser == payer && candidates == [chiId] && !candidates.contains plain &&
    search.shuffleDeckOwner == some opponent && search.shuffleAfter && deck == .player opponent .deck &&
    (finished.zone (.player opponent .banished)).length == (if chooseChi then 1 else 0) &&
    controlledPermanentCount finished payer EVR.EVR_195.id == (if chooseChi then 1 else 0)

private def shoes : Option Bool := do
  let card := PEN.PEN_298_Y
  let (s, attack) ← attackFixture (board [card, deckAttack 5]) card
  let (s, enemy) ← addObject s .stack {
    kind := .card ⟨s.nextId⟩ (deckAttack 5).id, owner := opponent, controller := opponent, timestamp := ⟨0⟩ }
  let (s, hidden) ← placeInHand s opponent (deckAttack 5)
  let (s, ours) ← placeCard s payer .hand (deckAttack 5)
  let link := linkFixture s attack
  let s := { s with combat := some { step := .reaction, links := [link] } }
  let buffed := applyChainLinkMod s payer attack [] .self_ (.addPower (.const 3)) .thisChainLink
  let buffedLink ← buffed.combat.bind CombatChain.activeLink?
  let reset := applyChainLinkMod buffed payer attack [] .self_ (.addPower (.const (-3))) .thisChainLink
  let resetLink ← reset.combat.bind CombatChain.activeLink?
  let crushed := { buffedLink with hit := true, damageDealt := 4 }
  let [reward] := attackDamageTriggers buffed crushed | none
  let (finished, _) ← (advance 64 { buffed with
    pending := [.run payer attack false [] [reward.effect], .priority payer 0] } []).toOption
  let ownTurnEnded := finished.finishTurnEffects
  let opponentTurnEnded := ({ ownTurnEnded with active := some opponent, turn := finished.turn + 1 }).finishTurnEffects
  let hasBase (state : GameState) (id : ObjId) (power defense : Int) :=
    (state.characteristics id).any (fun chars => chars.basePower == some power && chars.baseDefense == some defense)
  return card.wfBool && linkAttackPower s link == 3 && linkAttackPower buffed buffedLink == 7 &&
    linkAttackPower reset resetLink == 3 &&
    hasBase finished enemy 3 2 && hasBase finished hidden 5 3 && hasBase finished ours 5 3 &&
    hasBase ownTurnEnded enemy 3 2 && hasBase opponentTurnEnded enemy 5 3

#guard [false, true].all fun removed => glyph removed == some true
#guard [false, true].all fun phantasm => lunar phantasm == some true
#guard [false, true].all fun chosen => mist chosen == some true
#guard shoes == some true

end FabTest.PenTargetsAndCopies
