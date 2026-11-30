module

import FabTest.EleFusionFixtures
meta import FabTest.EleFusionFixtures

/-! # Tales of Aria Lightning timing and next-card grants -/

namespace FabTest.EleLightningTimingSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 8, actionPoints := 3 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def attack (name : String) (talent : Talent) (power : Int) (cost : Nat) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some 2,
               cost := some { resources := cost, actionPoints := 1 }, supertypes := [.talent talent] } }

private def finish (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth ++ passBoth))

-- ELE176 grants an action point during its controller's action phase,
-- including when it is played with zero action points.
private def blink (ownTurn : Bool) : Option Bool := do
  let body : Effect := .prim (.gainAP .controller (.const 1))
  let card : CardDef :=
    { id := ⟨"simulation-lightning-instant-action-point"⟩
      front := { name := "Test instant creating an action point", types := [.instant],
                 supertypes := [.talent .lightning], pitch := some 3,
                 cost := some {}, playEffect := some { body } } }
  let starter := attack "Test attack made playable by an action point" .lightning 2 0
  let active := if ownTurn then payer else opponent
  let ready := { (board [card, starter]).setPool payer {} with active := some active }
  let (held, source) ← placeInHand ready payer card
  let (waiting, id) ← placeInHand held payer starter
  let paid ← runActions waiting [play source]
  let resolved ← runActions paid passBoth
  let beforeStart := { waiting with phase := .startPhase }
  let afterEnd := { waiting with phase := .endPhase }
  let attempt (state : GameState) := (execPrim state payer source [] (.gainAP .controller (.const 1))).1
  return (paid.poolOf payer).actionPoints == 0 &&
    (resolved.poolOf payer).actionPoints == (if ownTurn then 1 else 0) &&
    (legalActions resolved).contains (play id) == ownTurn &&
    ((attempt beforeStart).poolOf payer).actionPoints == 0 &&
    ((attempt afterEnd).poolOf payer).actionPoints == 0

#guard [true, false].all fun ownTurn => blink ownTurn == some true

-- ELE177–ELE179 treat both action kinds as candidates and leave the grant
-- intact across a nonqualifying card.
private def flash (floor : Nat) (asAttack expires : Bool) : Option Bool := do
  let setup : CardDef :=
    { id := ⟨"simulation-flash-next-action-grant"⟩
      front := { name := "Test Lightning next-action setup", types := [.action], keywords := [.goAgain],
                 supertypes := [.talent .lightning], defense := some 2, cost := some { actionPoints := 1 } } }
  let cheap : CardDef :=
    { id := ⟨"simulation-flash-excluded-card"⟩
      front := { name := "Test spell outside Flash minimum", types := if floor == 0 then [.instant] else [.action],
                 cost := some { resources := floor - 1 } } }
  let tagged := attack "Test card exactly at the cost floor" .lightning 3 floor
  let card := if asAttack then tagged else { tagged with front := { tagged.front with subtypes := [] } }
  let (held, source) ← placeInHand (board [setup, cheap, card]) payer setup
  let (withCheap, skip) ← placeInHand held payer cheap
  let (withFirst, first) ← placeInHand withCheap payer card
  let (ready, second) ← placeInHand withFirst payer card
  let prepared ← runActions ready (play source :: passBoth)
  let marker : ContinuousEffect :=
    { id := prepared.nextTimestamp, source, controller := payer, target := .objects [],
      op := .grantKeyword .goAgain, duration := .thisTurn, timestamp := ⟨prepared.nextTimestamp⟩ }
  let enabled := { prepared with activeEffects := [marker], nextTimestamp := prepared.nextTimestamp + 1 }
  let payAndObserve (state : GameState) (source : ObjId) (isAttack : Bool) :
      Option (GameState × Bool) := do
    let paid ← runActions state [play source]
    let layer ← (paid.zone .stack).head?
    let face ← paid.objectFace? layer
    let info ← paid.layerMeta.get? layer.n
    let claims := face.hasType .action && face.cost.any (fun cost => cost.resources >= floor) &&
      paid.activeEffects.any (·.id == marker.id)
    let staged := if claims then
      let marked := if isAttack then { info with attackKeywords := [.goAgain] } else { info with goAgain := true }
      { paid with layerMeta := paid.layerMeta.insert layer.n marked
                  activeEffects := paid.activeEffects.filter (·.id != marker.id) }
      else paid
    if !isAttack then
      let result ← runActions staged passBoth
      return (result, (result.poolOf payer).actionPoints > (paid.poolOf payer).actionPoints)
    else
      let defending ← runActions staged (passBoth ++ passBoth)
      let link ← defending.combat.bind CombatChain.activeLink?
      let result ← finish defending
      return (result, linkHasKeyword defending link .goAgain)
  let (skipped, wrong) ← payAndObserve enabled skip false
  let before := if expires then { skipped.finishTurnEffects with turn := skipped.turn + 1 } else skipped
  let (firstHit, a) ← payAndObserve before first asAttack
  let (finished, b) ← payAndObserve firstHit second asAttack
  return !wrong && skipped.activeEffects == [marker] && a == !expires && !b &&
    firstHit.activeEffects.isEmpty && (finished.poolOf payer).resources == 8 - floor * 2 - (floor - 1)

#guard [0, 1, 2].all fun floor => [true, false].all fun attack => [true, false].all fun expires =>
  flash floor attack expires == some true

-- ELE180–ELE182 add Go Again only when the first qualifying attack fused.
private def weave (amount : Int) (fused elemental : Bool) : Option Bool := do
  let eligible := attack "Test Lightning or Elemental attack qualifying for Weave" (if elemental then .elemental else .lightning) 3 0
  let skip := attack "Test other attack skipped by Lightning grant" .earth 2 0
  let filter := { CardFilter.attackAction with nameIn := [eligible.front.name] }
  let spell : CardDef :=
    { id := ⟨"simulation-weave-lightning-setup"⟩
      front := { name := "Test Lightning attack grant", types := [.action], keywords := [.goAgain],
                 cost := some { actionPoints := 1 }, defense := some 2,
                 playEffect := some { body := .grant (.nextCardPlayed filter) (.addPower (.const amount)) .thisTurn } } }
  let material := attack "Test Lightning material" .lightning 1 0
  let (held, source) ← placeInHand (board [eligible, skip, spell, material]) payer spell
  let (withSkip, a) ← placeInHand held payer skip
  let (withFirst, b) ← placeInHand withSkip payer eligible
  let (withLater, c) ← placeInHand withFirst payer eligible
  let (ready, proof) ← placeInHand withLater payer material
  let prepared ← runActions ready (play source :: passBoth)
  let earlier ← runActions prepared (play a :: (passBoth ++ passBoth))
  let earlierLink ← earlier.combat.bind CombatChain.activeLink?
  let skipped ← finish earlier
  let (paid, _) ← playWithFusion skipped payer b [.talent .lightning] true (if fused then [proof] else [])
  let layer ← (paid.zone .stack).head?
  let data ← paid.layerMeta.get? layer.n
  let enhanced := if data.additionalCostPaid && data.attackPowerBonus > 0 then
    { paid with layerMeta := paid.layerMeta.insert layer.n { data with attackKeywords := [.goAgain] } } else paid
  let defending ← runActions enhanced (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let before ← finish defending
  let later ← runActions before (play c :: (passBoth ++ passBoth))
  let nextLink ← later.combat.bind CombatChain.activeLink?
  return skipped.activeEffects.length == 1 && paid.activeEffects.isEmpty &&
    linkAttackPower earlier earlierLink == 2 && data.attackPowerBonus == amount &&
    linkAttackPower defending link == (3 + amount).toNat &&
    linkHasKeyword defending link .goAgain == fused &&
    (before.poolOf payer).actionPoints == (if fused then 2 else 1) &&
    linkAttackPower later nextLink == 3 && !linkHasKeyword later nextLink .goAgain

#guard [3, 2, 1].all fun amount => [true, false].all fun fused => [true, false].all fun elemental =>
  weave amount fused elemental == some true

-- ELE201 pays the item sacrifice after a Lightning Fusion and grants
-- Go Again to the targeted action layer, including a non-attack layer.
private def amulet (talent : Talent) (fused asAttack printed : Bool) : Option Bool := do
  let item : CardDef :=
    { id := ⟨"simulation-lightning-fusion-action-target-item"⟩
      front := { name := "Test Lightning Fusion activation item", types := [.action], subtypes := [.item],
                 supertypes := [.talent .lightning], keywords := [.goAgain],
                 abilities := [.activated .instant false {} [{ cost := .destroySelf }] none false { body := .nop }] } }
  let starter := attack "Test earlier Fusion attack" .elemental 2 0
  let proof := attack "Test selected material for item" talent 1 0
  let base := attack "Test action card targeted by an item" .elemental 2 0
  let flags := if printed then [KeywordInst.goAgain] else []
  let target := { base with front := { base.front with
    subtypes := if asAttack then [.attack] else [], keywords := flags } }
  let ready := (board [item, starter, proof, target]).setPool payer { actionPoints := 2 }
  let (held, id) ← placeInHand ready payer item
  let (withStarter, earlier) ← placeInHand held payer starter
  let (withProof, material) ← placeInHand withStarter payer proof
  let (withTarget, obj) ← placeInHand withProof payer target
  let prepared ← runActions withTarget (play id :: passBoth)
  let source ← (prepared.zone (.player payer .permanent)).head?
  let (paid, events) ← playWithFusion prepared payer earlier [.talent talent] true (if fused then [material] else [])
  let defending ← runActions paid (passBoth ++ passBoth)
  let after ← finish defending
  let next ← runActions after [play obj]
  let [layer] ← some (next.zone .stack) | none
  let qualified := talent == .lightning && events.contains (.revealed payer material proof.id)
  let activate : Action := ⟨.player payer, .activateAbility source 0 none⟩
  let declared ← if qualified then runActions next [activate] else some next
  let resolved ← if qualified then runActions declared passBoth else some declared
  let info ← resolved.layerMeta.get? layer.n
  let grant := if asAttack then { info with attackKeywords := [.goAgain] } else { info with goAgain := true }
  let amended := if qualified then { resolved with layerMeta := resolved.layerMeta.insert layer.n grant } else resolved
  let finished ← if asAttack then do
    let defending ← runActions amended (passBoth ++ passBoth)
    finish defending
    else runActions amended passBoth
  return (next.poolOf payer).actionPoints == 0 && qualified == (fused && talent == .lightning) &&
    (declared.locate source).isNone == qualified && (declared.zone .stack).contains layer &&
    (finished.poolOf payer).actionPoints == (if qualified || printed then 1 else 0)

#guard [.earth, .lightning].all fun talent => [true, false].all fun fused =>
  [true, false].all fun attack => [true, false].all fun printed => amulet talent fused attack printed == some true

end FabTest.EleLightningTimingSimulations
