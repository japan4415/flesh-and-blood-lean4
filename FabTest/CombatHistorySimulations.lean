module

import FabCards.IAR
import FabCards.MPA
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabCards.MPA
meta import FabTest.CruSimulationFixtures

namespace FabTest.CombatHistorySimulations

open Fab FabTest.CruSimulationFixtures

private def gate := FabCards.IAR.IAR_222
private def spare := FabCards.WTR.WTR_203_R
private def bloodrot := FabCards.OUT.Meta.OUT_234_meta
private def frailty := FabCards.OUT.Meta.OUT_235_meta
private def inertia := FabCards.OUT.Meta.OUT_236_meta
private def wall : CardDef :=
  { id := ⟨"combat-history-block-fixture"⟩
    front := { name := "Block fixture", types := [.action], defense := some 2 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[gate, spare, wall, bloodrot, frailty, inertia] ++ cards⟩,
      active := some payer, turn := 4, phase := .actionPhase,
      turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 30).setPool payer { resources := 12, actionPoints := 1 }

private def carryGate (state : GameState) (card : ObjId) : Option GameState := do
  let ready := createTokens state payer gate.id 1
  let [source] ← some (ready.zone (.player payer .permanent)) | none
  runActions ready (⟨.player payer, .activateAbility source 0 (some card)⟩ :: passBoth)

private def play (card : ObjId) : Action := ⟨.player payer, .playCard card⟩

private def inferHit (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def resolveTrigger (s : GameState) : Option GameState := do
  let [trigger] ← some s.pendingTriggers | none
  runActions s ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

private def shadowrealm (card : CardDef) (fromBanish : Bool) (keyword : Option KeywordInst) : Option Bool := do
  let (s, guardCard) ← placeInHand (board [card]) opponent wall
  let (s, source) ← placeCard s payer (if fromBanish then .banished else .hand) card
  let ready ← if fromBanish then carryGate s source else some s
  let onStack ← runActions ready [play source]
  let [layer] ← some (onStack.zone .stack) | none
  let expected := (card.front.power.getD 0) + (if fromBanish then 1 else 0)
  let attacking ← runActions onStack (passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let block ← runActions attacking [⟨.player opponent, .defendCard guardCard⟩]
  let dealt ← inferHit block
  let shouldHeal := keyword.isNone && fromBanish
  let finished ← if shouldHeal then resolveTrigger dealt else some dealt
  return (onStack.characteristics layer).any (fun chars => chars.power == some expected) &&
    linkAttackPower attacking link == expected.toNat && link.playedFromBanished == fromBanish &&
    keyword.all (fun kw => linkHasKeyword attacking link kw == fromBanish) &&
    dealt.pendingTriggers.length == (if shouldHeal then 1 else 0) &&
    finished.lifeOf payer == (20 + if shouldHeal then expected - 2 else 0) &&
    finished.lifeOf opponent == 30 - (expected - 2)

#guard [true, false].all fun fromBanish =>
  shadowrealm FabCards.IAR.IAR_174_B fromBanish none == some true &&
  shadowrealm FabCards.IAR.IAR_175_R fromBanish (some .overpower) == some true &&
  shadowrealm FabCards.IAR.IAR_176_Y fromBanish (some .goAgain) == some true

private def rememberedBanish (card : CardDef) (keyword : KeywordInst) (owner : PlayerId) : Option Bool := do
  let (existing, _) ← placeCard (board [card]) payer .banished spare
  let (deck, top) ← placeCard existing owner .deck spare
  let (moved, _) ← (advance 64 { deck with pending := [
    .run payer ⟨0⟩ false [] [.prim (.banishTopDeck (.seated owner) 1 false)] ] } []).toOption
  let (ready, source) ← placeInHand { moved with pending := [.priority payer 0] } payer card
  let attacking ← runActions ready (play source :: passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let (cleared, _) ← (advance 64 { moved with pending := [.endTurnCleanup payer] } []).toOption
  return existing.cardsEnteredBanishedThisTurn.isEmpty &&
    moved.cardsEnteredBanishedThisTurn == [owner] && (moved.locate top).isNone &&
    linkHasKeyword attacking link keyword == (owner == payer) && cleared.cardsEnteredBanishedThisTurn.isEmpty

#guard [payer, opponent].all fun owner =>
  rememberedBanish FabCards.IAR.IAR_230_R .goAgain owner == some true &&
  rememberedBanish FabCards.IAR.IAR_231_R .overpower owner == some true

private def weapon (subtype : Subtype) : CardDef :=
  { id := ⟨"combat-history-weapon-fixture"⟩
    front := { name := "Weapon hit fixture", types := [.weapon], subtypes := [subtype, .oneHanded],
               power := some 2, keywords := [.goAgain],
               abilities := [Ability.activated .action true { actionPoints := 1 } [] none true {
                 body := .prim .weaponAttack }] } }

private def priorWeapon (s : GameState) (card : CardDef) (didHit : Bool) : Option GameState := do
  let (s, source) ← placeCard s payer .weapon card
  let (s, defender) ← placeInHand s opponent wall
  let defending ← runActions s (⟨.player payer, .attackWeapon source⟩ :: (passBoth ++ passBoth))
  let blocked ← if didHit then some defending else runActions defending [⟨.player opponent, .defendCard defender⟩]
  let dealt ← inferHit blocked
  runActions dealt passBoth

private def wounds (card : CardDef) (reward : Nat) (subtype : Subtype) (didHit : Bool) : Option Bool := do
  let w := weapon subtype
  let (s, _) ← placeCard (board [card, w]) opponent .deck spare
  let (s, _) ← placeCard s opponent .deck spare
  let (s, source) ← placeInHand s payer card
  let ready ← priorWeapon s w didHit
  let defending ← runActions ready (play source :: (passBoth ++ passBoth))
  let dealt ← inferHit defending
  let shouldTrigger := subtype == .dagger && didHit
  let settled ← if shouldTrigger then resolveTrigger dealt else some dealt
  let finished ← if shouldTrigger && reward == 2 then runActions settled [⟨.player payer, .pickMode 2⟩] else some settled
  let has token := controlledPermanentCount finished opponent token == 1
  return dealt.pendingTriggers.length == (if shouldTrigger then 1 else 0) &&
    (finished.zone (.player opponent .banished)).length == (if shouldTrigger && reward == 1 then 2 else 0) &&
    has bloodrot.id == (shouldTrigger && reward == 2) &&
    finished.lifeOf opponent == dealt.lifeOf opponent - (if shouldTrigger && reward == 0 then 1 else 0)

#guard [(FabCards.MPA.MPA_049_R, 0), (FabCards.MPA.MPA_050_R, 1), (FabCards.MPA.MPA_051_R, 2)].all
  fun (card, reward) => wounds card reward .dagger true == some true &&
    wounds card reward .dagger false == some true && wounds card reward .sword true == some true

private def funded (completed : Bool) : Option Bool := do
  let card := FabCards.MPA.MPA_068_B
  let (s, id) ← placeInHand (board [card]) payer card
  let completedContract : PendingTrigger :=
    { id := 0, source := id, sourceLki := captureLki s id payer, controller := payer, effect := .nop }
  let marked := queueContractCompletions s (if completed then [(completedContract, false)] else [])
  let ready := { marked with pendingTriggers := [] }
  let result ← runActions ready (play id :: passBoth)
  return ready.completedContractsThisTurn.contains payer == completed &&
    (result.zone (.player payer .permanent)).isEmpty &&
    [bloodrot, frailty, inertia].all (fun disease =>
      controlledPermanentCount result opponent disease.id == (if completed then 1 else 0))

#guard [true, false].all fun completed => funded completed == some true

end FabTest.CombatHistorySimulations
