module

import FabCards.DYN
import FabCards.IAR
import FabCards.MST
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.DYN
meta import FabCards.IAR
meta import FabCards.MST
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.CreatedCardSimulations

open Fab FabTest.CruSimulationFixtures

private def tiger := FabCards.DYN.DYN_065
private def corpse := FabCards.IAR.IAR_090
private def gate := FabCards.IAR.IAR_222
private def ordinary := FabCards.WTR.WTR_203_R

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { config := .ccDuel, cards := ⟨[tiger, corpse, gate, ordinary] ++ cards⟩, active := some payer,
      turn := 5, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 28).setLife opponent 26).setPool payer { actionPoints := 4, resources := 12 }

private def play (source : ObjId) : Action := ⟨.player payer, .playCard source⟩

private def startAttack (s : GameState) (source : ObjId) : Option GameState :=
  runActions s (play source :: (passBoth ++ passBoth))

private def finishLink (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def resolveTriggers (s : GameState) : Option GameState := do
  let count := s.pendingTriggers.length
  if count == 0 then some s else
    let stacked ← runActions s (⟨.player payer, .pickTriggerStart payer⟩ ::
      s.pendingTriggers.map (fun t => ⟨.player payer, .pickTrigger t.id⟩))
    if s.phase == .startPhase then some stacked
    else runActions stacked (List.replicate count passBoth).flatten

private def produced (s : GameState) (id : ObjId) (card : CardDef) : Bool :=
  (s.obj? id).any (fun obj => obj.kind == .createdCard card.id && obj.owner == payer && obj.controller == payer)

private def predatoryStreak (base : CardDef) (count : Nat) : Option Bool := do
  let (s, source) ← placeInHand (board [base]) payer base
  let paid ← runActions s [play source, ⟨.player payer, .pass⟩]
  let (loaded, events) ← (step 64 paid ⟨.player opponent, .pass⟩).toOption
  let away := loaded.zone (.player payer .banished)
  let id ← away.head?
  let attacking ← startAttack loaded id
  let link ← attacking.combat.bind CombatChain.activeLink?
  let attackId ← link.attack
  let finished ← finishLink attacking >>= fun settling => runActions settling passBoth
  return away.length == count && away.all (fun id => produced loaded id tiger) &&
    away.all (fun id => events.contains (.cardCreated payer payer id tiger.id (.player payer .banished))) &&
    loaded.physIds == s.physIds && loaded.cardsEnteredBanishedThisTurn == List.replicate count payer &&
    canPlayFromBanished loaded payer id && !canPlayFromBanished loaded.finishTurnEffects payer id &&
    produced attacking attackId tiger && link.playedFromBanished &&
    linkAttackPower attacking link == 0 && linkHasKeyword attacking link .goAgain &&
    (finished.poolOf payer).actionPoints == 4 && (finished.zone (.player payer .graveyard)).length == 1 &&
    (finished.zone (.player payer .outside)).isEmpty && finished.physIds == s.physIds &&
    !tiger.isDeckCard && tiger.isDeckCardType

#guard [(FabCards.DYN.DYN_062_R, 3), (FabCards.DYN.DYN_063_Y, 2), (FabCards.DYN.DYN_064_B, 1)].all
  fun (base, count) => predatoryStreak base count == some true

private def roar : Option Bool := do
  let card := FabCards.DYN.DYN_049_Y
  let (s, source) ← placeInHand (board [card]) payer card
  let resolved ← runActions s (play source :: passBoth)
  let [id] := resolved.zone (.player payer .hand) | none
  let attacking ← startAttack resolved id
  let link ← attacking.combat.bind CombatChain.activeLink?
  return produced resolved id tiger && linkAttackPower attacking link == 1 &&
    linkHasKeyword attacking link .goAgain

#guard roar == some true

private def blessing (base : CardDef) (banished : Bool) (amount : Nat) : Option Bool := do
  let (s, source) ← placeInHand (board [base]) payer base
  let arrived ← runActions s (play source :: passBoth)
  let (waiting, _) ← (advance 64 { arrived with pending :=
    [.startPhaseWork payer, .actionPhaseStart payer] } []).toOption
  let prepared ← resolveTriggers waiting
  let zone := Zone.player payer (if banished then .banished else .hand)
  let [id] := prepared.zone zone | none
  let attacking ← startAttack prepared id
  let link ← attacking.combat.bind CombatChain.activeLink?
  return produced prepared id tiger && controlledPermanentCount prepared payer base.id == 0 &&
    link.playedFromBanished == banished && linkAttackPower attacking link == amount

#guard [(FabCards.DYN.DYN_053_R, 3), (FabCards.DYN.DYN_054_Y, 2), (FabCards.DYN.DYN_055_B, 1)].all
  fun (card, amount) => blessing card true amount == some true
#guard blessing FabCards.DYN.DYN_048_B false 0 == some true

private def groupHit (card : CardDef) (blocked : Bool) : Option Bool := do
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, blocker) ← placeInHand s opponent ordinary
  let s := updateSingleObject s blocker (fun obj => { obj with minusDefenseCounters := 0 })
  let attacked ← startAttack s source
  let defended ← if blocked then
      runActions attacked [⟨.player opponent, .defendCard blocker⟩]
    else some attacked
  let hitWindow ← runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let hit := (hitWindow.combat.bind CombatChain.activeLink?).any (·.hit)
  let after ← resolveTriggers hitWindow
  let away := after.zone (.player payer .banished)
  return away.length == (if hit then 1 else 0) &&
    away.all (fun id => produced after id tiger && canPlayFromBanished after payer id) &&
    (!blocked || (card.front.power.getD 0 ≤ ordinary.front.defense.getD 0) == !hit)

#guard [FabCards.DYN.DYN_050_R, FabCards.DYN.DYN_051_Y, FabCards.DYN.DYN_052_B,
  FabCards.MST.MST_173_R, FabCards.MST.MST_174_Y, FabCards.MST.MST_175_B].all fun card =>
    [true, false].all fun blocked => groupHit card blocked == some true

private def bluePitch := FabCards.WTR.WTR_190_B

private def tigerAttack (base : CardDef) (blue : Bool) : Option Bool := do
  let (ready, pitchId) ← placeInHand (board [base, bluePitch]) payer (if blue then bluePitch else ordinary)
  let (s, _, _) ← pitchOne ready payer pitchId
  let (s, id) ← placeInHand s payer base
  let stack ← runActions s (play id :: passBoth)
  let ready ← resolveTriggers stack
  let inHand := ready.zone (.player payer .hand)
  return inHand.length == (if blue then 1 else 0) && inHand.all (fun id => produced ready id tiger)

#guard [FabCards.MST.MST_057_R, FabCards.MST.MST_058_Y, FabCards.MST.MST_059_B,
  FabCards.MST.MST_060_R, FabCards.MST.MST_061_Y, FabCards.MST.MST_062_B].all fun card =>
    [true, false].all fun blue => tigerAttack card blue == some true

private def tigerIncantation (base : CardDef) (power : Nat) : Option Bool := do
  let (ready, pitchId) ← placeInHand (board [base, bluePitch]) payer bluePitch
  let (s, _, _) ← pitchOne ready payer pitchId
  let (s, id) ← placeInHand s payer base
  let supplied ← runActions s (play id :: passBoth)
  let [tigerId] := supplied.zone (.player payer .hand) | none
  let attack ← startAttack supplied tigerId
  let link ← attack.combat.bind CombatChain.activeLink?
  return produced supplied tigerId tiger && linkAttackPower attack link == power

#guard [(FabCards.MST.MST_063_R, 3), (FabCards.MST.MST_064_Y, 2), (FabCards.MST.MST_065_B, 1)].all
  fun (card, power) => tigerIncantation card power == some true

private def createCorpse (s : GameState) (source : ObjId) : Option GameState := do
  let frame := Frame.run payer source false [] [FabCards.IAR.corruptedCorpse]
  let (created, _) ← (advance 64 { s with pending := frame :: s.pending } []).toOption
  return created

private def corpseLeavesGame : Option Bool := do
  let s := createTokens (board []) payer gate.id 1
  let gateId ← (s.zone (.player payer .permanent)).head?
  let producedCorpse ← createCorpse s gateId
  let [id] := producedCorpse.zone (.player payer .banished) | none
  let permission ← runActions producedCorpse (⟨.player payer, .activateAbility gateId 0 (some id)⟩ :: passBoth)
  let summoned ← runActions permission (play id :: passBoth)
  let [ally] := summoned.zone (.player payer .permanent) | none
  let damage : Effect := .prim (.dealDamageToLiving .arcane (.declared ally) (.const 3))
  let (dead, _) ← (advance 64 { summoned with pending :=
    [.run opponent ⟨0⟩ false [] [damage], .gameStateProcess, .priority payer 0] } []).toOption
  return produced producedCorpse id corpse && !corpse.isDeckCard &&
    !canPlayFromBanished producedCorpse payer id && canPlayFromBanished permission payer id &&
    produced summoned ally corpse && (livingPermanent? summoned ally).isSome &&
    (dead.locate ally).isNone && (dead.zone (.player payer .graveyard)).isEmpty &&
    (dead.zone (.player payer .outside)).isEmpty && dead.physIds.isEmpty

#guard corpseLeavesGame == some true

private def paws : Option Bool := do
  let source := FabCards.TCC.TCC_082
  let (s, id) ← placeCard (board [source]) payer .legs source
  let (paid, events) ← (step 64 s ⟨.player payer, .activateAbility id 0⟩).toOption
  let settled ← runActions paid passBoth
  let [created] := settled.zone (.player payer .banished) | none
  return events.contains (.destroyed id) && produced settled created tiger &&
    canPlayFromBanished settled payer created && (settled.poolOf payer).actionPoints == 4

#guard paws == some true

private def stride : Option Bool := do
  let source := FabCards.MST.MST_050
  let (s, id) ← placeCard (board [source]) payer .legs source
  let (s, attackId) ← placeInHand s opponent ordinary
  let ready := { s.setPool opponent { actionPoints := 1, resources := 4 } with
    active := some opponent
    pending := [.priority opponent 0] }
  let passes := [⟨.player opponent, .pass⟩, ⟨.player payer, .pass⟩]
  let defend ← runActions ready (⟨.player opponent, .playCard attackId⟩ :: (passes ++ passes))
  let queued ← runActions defend [⟨.player payer, .defendCard id⟩, ⟨.player payer, .defendDone⟩]
  let t ← queued.pendingTriggers.head?
  let resolved ← runActions queued ([⟨.player opponent, .pickTriggerStart payer⟩,
    ⟨.player payer, .pickTrigger t.id⟩] ++ passes)
  let [created] := resolved.zone (.player payer .hand) | none
  return produced resolved created tiger && t.source == id

#guard stride == some true

private def breed (card : CardDef) (precededByTiger : Bool) : Option Bool := do
  let (s, follow) ← placeInHand (board [card]) payer card
  let first := if precededByTiger then tiger else ordinary
  let (s, firstId) ← placeInHand s payer first
  let between ← startAttack s firstId >>= finishLink
  let waiting ← runActions between (play follow :: passBoth)
  let after ← resolveTriggers waiting
  let link ← after.combat.bind CombatChain.activeLink?
  let generated := after.zone (.player payer .banished)
  return link.linkId.n == 2 && linkHasKeyword after link .goAgain == precededByTiger &&
    generated.length == (if precededByTiger then 1 else 0) &&
    generated.all (fun id => produced after id tiger && canPlayFromBanished after payer id)

#guard [FabCards.MST.MST_176_R, FabCards.MST.MST_177_Y, FabCards.MST.MST_178_B].all fun card =>
  [true, false].all fun previous => breed card previous == some true

private def commit (card : CardDef) (modifier : Nat) (block : Bool) : Option Bool := do
  let shield := { ordinary with
    id := ⟨"corpse-creation-test-block"⟩
    front := { ordinary.front with defense := some 10 } }
  let (s, id) ← placeInHand (board [card, shield]) payer card
  let (s, source) ← placeInHand s payer ordinary
  let (s, defender) ← placeInHand s opponent shield
  let prepared ← runActions s (play id :: passBoth)
  let attacking ← startAttack prepared source
  let link ← attacking.combat.bind CombatChain.activeLink?
  let defended ← if block then runActions attacking [⟨.player opponent, .defendCard defender⟩] else some attacking
  let hit ← runActions defended (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let after ← resolveTriggers hit
  let away := after.zone (.player payer .banished)
  return linkAttackPower attacking link == (ordinary.front.power.getD 0).toNat + modifier &&
    away.length == (if block then 0 else 1) && away.all (fun id => produced after id corpse) &&
    away.all (fun id => !canPlayFromBanished after payer id)

#guard [(FabCards.IAR.IAR_060_R, 3), (FabCards.IAR.IAR_061_Y, 2), (FabCards.IAR.IAR_062_B, 1)].all
  fun (card, bonus) => [true, false].all fun block => commit card bonus block == some true

private def stench (card : CardDef) (accept : Bool) : Option Bool := do
  let zombie := FabCards.IAR.IAR_063_R
  let (s, id) ← placeInHand (board [card, zombie]) payer card
  let (s, discarding) ← placeInHand s payer zombie
  let (s, other) ← placeInHand s payer ordinary
  let triggered ← runActions s (play id :: passBoth)
  let choice ← resolveTriggers triggered
  let selected ← runActions choice [⟨.player payer, .pickMay accept⟩]
  let done ← if accept then runActions selected [⟨.player payer, .pickDiscardCard discarding⟩] else some selected
  let away := done.zone (.player payer .banished)
  return away.length == (if accept then 1 else 0) && away.all (fun id => produced done id corpse) &&
    (done.zone (.player payer .hand)).contains other &&
    (done.zone (.player payer .hand)).contains discarding == !accept

#guard [FabCards.IAR.IAR_069_R, FabCards.IAR.IAR_070_Y, FabCards.IAR.IAR_071_B].all fun card =>
  [true, false].all fun accept => stench card accept == some true

private def swipe (combo : Bool) : Option Bool := do
  let card := FabCards.DYN.DYN_047_R
  let (s, source) ← placeInHand (board [card]) payer card
  let start := Frame.run payer source false [] [FabCards.DYN.createTiger 2 .hand]
  let (seeded, _) ← (advance 64 { s with pending := start :: s.pending } []).toOption
  let trail := (seeded.zone (.player payer .hand)).filter (· != source)
  let after ← trail.foldlM (fun ready id => startAttack ready id >>= finishLink) seeded
  let ready ← if combo then some after else do
    let (after, other) ← placeInHand after payer ordinary
    startAttack after other >>= finishLink
  let attacking ← startAttack ready source
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← runActions attacking (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))
  let awarded ← resolveTriggers hit
  let banished := awarded.zone (.player payer .banished)
  return linkHasKeyword attacking link .goAgain == combo &&
    linkAttackPower attacking link == (card.front.power.getD 0).toNat + (if combo then 2 else 0) &&
    banished.length == (if combo then 2 else 0) &&
    banished.all (fun id => produced awarded id tiger && canPlayFromBanished awarded payer id)

#guard [true, false].all fun combo => swipe combo == some true

private def aspect (card : CardDef) (wanted prior : ColorStrip) : Option Bool := do
  let opening := { ordinary with
    id := ⟨"tiger-aspect-previous-attack"⟩
    front := { ordinary.front with color := some prior } }
  let (s, first) ← placeInHand (board [card, opening]) payer opening
  let (s, next) ← placeInHand s payer card
  let second ← startAttack s first >>= finishLink
  let fired ← runActions second (play next :: passBoth)
  let resolved ← resolveTriggers fired
  let link ← resolved.combat.bind CombatChain.activeLink?
  let created := resolved.zone (.player payer .banished)
  return linkHasKeyword resolved link .goAgain == (prior == wanted) &&
    created.length == (if prior == wanted then 1 else 0) &&
    created.all (fun id => produced resolved id tiger && canPlayFromBanished resolved payer id)

#guard [(FabCards.MST.MST_164_R, .red), (FabCards.MST.MST_165_Y, .yellow), (FabCards.MST.MST_166_B, .blue)].all
  fun (card, wanted) => [.red, .yellow, .blue].all fun prior => aspect card wanted prior == some true

end FabTest.CreatedCardSimulations
