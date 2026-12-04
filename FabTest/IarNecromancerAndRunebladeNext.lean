module

import FabCards.IAR
import FabTest.CruSimulationFixtures
meta import FabCards.IAR
meta import FabTest.CruSimulationFixtures

namespace FabTest.IarNecromancerAndRunebladeNext

open Fab FabCards FabTest.CruSimulationFixtures

private def rune := ARC.runechantToken
private def gate := IAR.IAR_222
private def runeFixture : CardDef := { rune with front := { rune.front with abilities := [] } }

private def strike : CardDef := {
  id := ⟨"IAR test Attack"⟩
  front := {
    name := "Test Attack", types := [.action], subtypes := [.attack], power := some 5,
    cost := some { actionPoints := 1, resources := 3 }, defense := some 10 } }

private def debt : CardDef := { strike with
  id := ⟨"IAR test Blood Debt Attack"⟩
  front := { strike.front with keywords := [.bloodDebt], name := "Test Blood Debt Attack" } }

private def ally : CardDef := {
  id := ⟨"IAR test Ally"⟩
  front := {
    name := "Test Ally", types := [.action], subtypes := [.ally], power := some 2, life := some 2 } }

private def aura : CardDef := {
  id := ⟨"IAR test Runechant Aura"⟩
  front := { name := "Test Runechant Aura", types := [.instant], subtypes := [.aura] } }

private def printableAura : CardDef := { aura with
  id := ⟨"IAR test self-play Runechant Aura"⟩
  front := { aura.front with abilities := [.static_ none .self_ .playableFromBanished] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (cards : List CardDef) (resources : Nat := 10) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, turn := 7, active := some payer, phase := .actionPhase,
    turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources }

private def execute (s : GameState) (controller : PlayerId) (source : ObjId)
    (effects : List Effect) : Option GameState := do
  let (done, _) ← (advance 64 { s with pending := [
    .run controller source false [] effects, .flushTriggers, .priority payer 0] } []).toOption
  return done

private def ownTokens (s : GameState) : Nat := (s.zone (.player payer .permanent)).countP fun id =>
  (s.obj? id).any (fun obj => obj.kind == .token rune.id)

private def stillHas (s : GameState) (p : PlayerId) (zone : ZoneKind) (card : CardDef) : Bool :=
  (s.zone (.player p zone)).any fun id => (s.cardDefOf? id).any (·.id == card.id)

private def corpseCover (cover : CardDef) (discard : Bool) : Option Bool := do
  let (s, hand) ← placeInHand (board [cover, strike, ally]) payer strike
  let (s, coverCard) ← placeInHand s opponent cover
  let (s, permanent) ← placeCard s opponent .permanent ally
  let (s, theirs) ← placeCard s payer .permanent ally
  let (s, held) ← placeInHand s opponent ally
  let attacking ← runActions s ([act (.playCard hand), act (AttackTarget.hero opponent).selection] ++
    passBoth ++ passBoth)
  let defending ← runActions attacking [defend (.defendCard coverCard)]
  let link ← defending.combat.bind CombatChain.activeLink?
  let [source] := link.defending | none
  let reacting ← runActions defending ([defend .defendDone] ++ passBoth ++ [act .pass])
  let aim (id : ObjId) : Action := defend (.activateAbility source 0 (some id))
  let options := legalActions reacting
  let paid ← runActions reacting [aim (if discard then held else permanent)]
  let guarded ← runActions paid passBoth.reverse
  let arcane : Effect := .prim (.dealDamage .arcane (.seated opponent) (.const 1))
  let nicked ← execute guarded payer hand [arcane]
  let hit ← execute nicked payer hand [arcane, arcane]
  return cover.wfBool && options.contains (aim held) && options.contains (aim permanent) &&
    !options.contains (aim theirs) && !options.contains (aim source) &&
    !(availableActivations guarded opponent).any (fun (object, _, _, _) => object == source) &&
    (paid.locate permanent).isNone == !discard && (paid.locate held).isNone == discard &&
    (paid.zone (.player opponent .graveyard)).length == 1 &&
    (guarded.lifeOf opponent == 30) && (nicked.lifeOf opponent == 30) && hit.lifeOf opponent == 29

#guard [IAR.IAR_097_R, IAR.IAR_098_Y, IAR.IAR_099_B].all fun card =>
  corpseCover card true == some true && corpseCover card false == some true

private def resolveRunechantPair (s : GameState) : Option GameState := do
  let [first, second] := s.pendingTriggers | none
  let choosing ← runActions s [act (.pickTriggerStart payer), act (.pickTrigger first.id)]
  runActions choosing (act (.pickTrigger second.id) :: passBoth ++ passBoth)

private def viserai (card : CardDef) (gateMode : Nat) : Option Bool := do
  let returnToFront := gateMode != 0
  let (s, hero) ← placeCard (board [card, runeFixture, gate, strike, debt, ally]) payer .hero card
  let (s, _) ← placeCard s payer .deck strike
  let (s, _) ← placeCard s payer .deck debt
  let (s, _) ← placeCard s payer .deck ally
  let create : Effect := .prim (.createToken .controller rune.id 2)
  let queued ← execute s payer hero [create, create]
  let traversed ← resolveRunechantPair queued
  let (ready, attack) ← placeInHand traversed payer debt
  let announced ← runActions ready (act (.playCard attack) :: passBoth)
  let firstLink ← announced.combat.bind CombatChain.activeLink?
  let beforeEnd ← match gateMode with
    | 0 => some traversed
    | 1 => execute traversed payer hero [.prim (.createToken .controller gate.id 1)]
    | _ => do
      let (s, target) ← placeCard traversed payer .banished debt
      let (s, source) ← addObject s (.player payer .permanent) (enteringToken s payer gate.id false)
      let used ← runActions s (act (.activateAbility source 0 (some target)) :: passBoth)
      if (used.locate source).isNone && canPlayFromBanished used payer target then some used else none
  let endPhase := beginEndPhase beforeEnd payer []
  let (choosing, _) ← (advance 64 { endPhase with pending := [.flushTriggers, .resolveStack] } []).toOption
  let [trigger] := choosing.pendingTriggers | none
  let resolved ← runActions choosing [act (.pickTriggerStart payer), act (.pickTrigger trigger.id)]
  let ended ← if returnToFront then runActions resolved [act (.pickMay true)] else some resolved
  return card.wfBool && ownTokens traversed == 4 && (traversed.zone (.player payer .banished)).length == 2 &&
    (traversed.obj? hero).any (·.faceState == .back) && traversed.lifeOf payer == 30 &&
    linkHasKeyword announced firstLink .goAgain &&
    (ended.obj? hero).any (·.faceState == if returnToFront then .front else .back) &&
    !(legalActions resolved).contains (act (.pickMay true)) == !returnToFront

#guard [IAR.IAR_106, IAR.IAR_107].all fun card =>
  viserai card 0 == some true && viserai card 1 == some true && viserai card 2 == some true

private def shadowThrone : Option Bool := do
  let throne := IAR.IAR_110_B
  let paidBy := IAR.IAR_114_R
  let hero := IAR.IAR_106
  let (s, _) ← placeCard (board [throne, hero, paidBy, strike, rune] 7) payer .hero hero
  let (s, banished) ← placeCard s payer .banished throne
  let (s, usurp) ← placeInHand s payer paidBy
  let (s, defenseCard) ← placeInHand s opponent strike
  let (s, _) ← placeCard s opponent .banished strike
  let (s, _) ← placeCard s opponent .banished strike
  let (s, hidden) ← placeCard s opponent .banished strike
  let s := updateSingleObject s hidden (fun object => { object with faceDown := true })
  let withRune := createTokens (s.setPool payer { actionPoints := 2, resources := 7 }) payer rune.id 1
  let paid ← runActions withRune [act (.playCard usurp)]
  let canAfter := canPlayFromBanished paid payer banished
  let first ← runActions paid (passBoth ++ passBoth)
  let blocked ← runActions first ([defend (.defendCard defenseCard), defend .defendDone] ++
    passBoth ++ passBoth ++ passBoth)
  let ready := (closeCombatChainStep blocked).1
  let played ← runActions ready (act (.playCard banished) :: passBoth ++ passBoth)
  let hit ← runActions played (defend .defendDone :: passBoth ++ passBoth)
  let exchanged ← resolveSingleTrigger hit
  return throne.wfBool && !canPlayFromBanished s payer banished && canAfter && paid.usurpersThisTurn.contains payer &&
    (modifiedCardPlayCost s payer throne).resources == 13 && (modifiedCardPlayCost ready payer throne).resources == 7 &&
    (played.poolOf payer).resources == 0 && hit.lifeOf opponent == 17 &&
    exchanged.lifeOf opponent == 15 && exchanged.lifeOf payer == 32 &&
    (exchanged.zone (.player opponent .banished)).length == 3 && (exchanged.faceUpBanishedContents opponent).isEmpty

#guard shadowThrone == some true

private def arknight (amount : Nat) : Option Bool := do
  let card := IAR.IAR_111_B
  let envy := IAR.IAR_152_Y
  let (s, source) ← placeCard (board [card, rune, envy]) payer .graveyard card
  let (s, _) ← placeCard s payer .permanent envy
  let s := createTokens (createTokens s payer rune.id 1) opponent rune.id 1
  let queued ← execute s opponent source [.prim (.banish .self_ false)]
  let choosing ← resolveSingleTrigger queued
  let settled ← runActions choosing [act (.pickMode amount)]
  return card.wfBool && (modifiedCardPlayCost s payer card).resources == 3 &&
    !(legalActions choosing).contains (defend (.pickMode amount)) &&
    !(legalActions choosing).contains (act (.pickMode 4)) &&
    settled.lifeOf payer == 30 - Int.ofNat amount && settled.lifeOf opponent == 30 && ownTokens settled == 1 + amount

#guard arknight 0 == some true
#guard arknight 2 == some true
#guard arknight 3 == some true

private def embraceSin (useEffect : Bool) : Option Bool := do
  let card := IAR.IAR_120_Y
  let (s, spell) ← placeInHand (board [card, strike, aura, printableAura]) payer card
  let resolved ← runActions s (act (.playCard spell) :: passBoth)
  let (s, printed) ← placeCard resolved payer .banished printableAura
  let (s, shared) ← placeCard s payer .banished aura
  let (s, remaining) ← placeCard s payer .banished aura
  let (s, unrelated) ← placeCard s payer .banished strike
  let (s, attack) ← placeInHand s payer strike
  let (s, fromHand) ← placeInHand s payer aura
  let afterHand ← runActions s (act (.playCard fromHand) :: passBoth)
  let choosing ← runActions afterHand [act (.playCard printed)]
  let resolved ← runActions choosing (act (.pickMode (if useEffect then 1 else 0)) :: passBoth)
  let spent ← if useEffect then some resolved else runActions resolved (act (.playCard shared) :: passBoth)
  let next ← runActions spent (act (.playCard attack) :: passBoth ++ passBoth)
  let link ← next.combat.bind CombatChain.activeLink?
  return card.wfBool && (legalActions choosing).contains (act (.pickMode 1)) &&
    canPlayFromBanished resolved payer remaining == !useEffect && !canPlayFromBanished resolved payer unrelated &&
    !canPlayFromBanished spent payer remaining && linkAttackPower next link == 7

#guard embraceSin false == some true
#guard embraceSin true == some true

private def sonata (amount : Nat) : Option Bool := do
  let card := IAR.IAR_144_B
  let envy := IAR.IAR_152_Y
  let envyFixture := { envy with front := { envy.front with abilities := [.static_ none .self_ .countsAsRunechant] } }
  let (s, spell) ← placeInHand (board [card, strike, runeFixture, envyFixture, ally]) payer card
  let (s, attack) ← placeInHand s payer strike
  let (s, nonRune) ← placeCard s payer .permanent ally
  let (s, counted) ← placeCard s payer .permanent envyFixture
  let s := createTokens (createTokens s payer rune.id 1) opponent rune.id 1
  let materials := (s.zone (.player payer .permanent)).filter (· != nonRune)
  let pickResources (n : Nat) := act (.pickVariableResources (some n))
  let choosingResources ← runActions s [act (.playCard spell)]
  let choosingMaterial ← runActions choosingResources [pickResources amount]
  let paid ← runActions choosingMaterial (((materials.take amount).map (fun id => act (.pickObjectTarget id))) ++ passBoth)
  let attacking ← runActions paid (act (.playCard attack) :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← runActions attacking (defend .defendDone :: passBoth ++ passBoth)
  let returned ← resolveSingleTrigger hit
  return card.wfBool && !(legalActions choosingResources).contains (pickResources 3) &&
    !(legalActions choosingMaterial).contains (act (.pickObjectTarget nonRune)) &&
    (paid.poolOf payer).resources == 10 - amount && ownTokens paid == 1 - amount &&
    (paid.locate counted).isNone == (amount == 2) &&
    (attacking.poolOf payer).resources == 7 && linkAttackPower attacking link == 5 + amount &&
    linkHasKeyword attacking link .overpower && ownTokens returned == (1 - amount) + amount

#guard sonata 0 == some true
#guard sonata 2 == some true

end FabTest.IarNecromancerAndRunebladeNext
