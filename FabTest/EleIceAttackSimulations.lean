module

import FabTest.EleFusionFixtures
import FabCards.ThroughEle
meta import FabTest.EleFusionFixtures
meta import FabCards.ThroughEle

/-! # Tales of Aria Ice pressure and combat tokens -/

namespace FabTest.EleIceAttackSimulations

open Fab FabTest.CruSimulationFixtures FabTest.EleFusionFixtures

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := GameConfig.ccDuel, cards := ⟨cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 30).setPool payer { resources := 4, actionPoints := 3 }

private def strike (name : String) (talent : Talent) (power : Int) (cost pitch : Nat) (defense : Int) : CardDef :=
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := [.attack], power := some power, defense := some defense,
               pitch := some pitch, cost := some { resources := cost, actionPoints := 1 },
               supertypes := [.talent talent] } }

private def token : CardDef :=
  { id := ⟨"simulation-ice-attack-frost-token"⟩
    front := { name := "Test frost token created on a hit", types := [.token], subtypes := [.aura] } }

private def play (obj : ObjId) : Action := ⟨.player payer, .playCard obj⟩

private def damage (state : GameState) : Option GameState :=
  runActions state (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth))

private def close (state : GameState) : Option GameState :=
  runActions state (passBoth ++ passBoth)

private def resolveHit (state : GameState) : Option GameState := do
  let [trigger] ← some state.pendingTriggers | none
  runActions state ([⟨.player payer, .pickTriggerStart payer⟩, ⟨.player payer, .pickTrigger trigger.id⟩] ++ passBoth)

-- ELE157–ELE159 create one token for a hit, while ELE160–ELE162 have
-- only their printed combat and pitch values. Exercise those on real actions.
private def printedAttack (vanilla : CardId) (power : Int) (pitch : Nat) (encounter blocked : Bool) : Option Bool := do
  let base := strike "Test standard Ice attack" .ice power 2 pitch (if encounter then 2 else 3)
  let reward : Ability := .triggered .onHit false none none
    { body := .prim (.createToken .defendingHero token.id 1) }
  let card ← if encounter then some { base with front := { base.front with abilities := [reward] } }
    else FabCards.throughEleDB.find? vanilla
  let wall := strike "Test full block for Frostbite" .earth 0 0 0 9
  let initial := (board [card, token, wall]).setPool payer { resources := 2 - pitch, actionPoints := 1 }
  let (held, source) ← placeInHand initial payer card
  let (withPitch, asset) ← placeInHand held payer card
  let (withBlock, normal) ← placeInHand withPitch opponent card
  let (ready, high) ← placeInHand withBlock opponent wall
  let paying ← runActions ready [play source]
  let (paid, events) ← (step 64 paying ⟨.player payer, .pitchCard asset⟩).toOption
  let [pitched] ← some (paid.zone (.player payer .pitch)) | none
  let defending ← runActions paid (passBoth ++ passBoth)
  let guarded ← runActions defending [⟨.player opponent, .defendCard (if blocked then high else normal)⟩]
  let defend ← guarded.combat.bind CombatChain.activeLink?
  let result ← damage guarded
  let active ← result.combat.bind CombatChain.activeLink?
  let fires := encounter && !blocked
  let finished ← if fires then resolveHit result else some result
  let expectedDefense := if blocked then 9 else if encounter then 2 else 3
  return events.contains (.pitched payer pitched pitch 0) &&
    (paid.poolOf payer).resources == pitch - 2 && linkAttackPower defending defend == power.toNat &&
    linkTotalDefense guarded defend == expectedDefense && active.hit == !blocked &&
    result.pendingTriggers.length == (if fires then 1 else 0) &&
    finished.lifeOf opponent == (if blocked then 30 else 30 - power + Int.ofNat expectedDefense) &&
    (finished.zone (.player opponent .permanent)).length == (if fires then 1 else 0)

#guard [(⟨"ELE_160_R"⟩, 6, 1), (⟨"ELE_161_Y"⟩, 5, 2), (⟨"ELE_162_B"⟩, 4, 3)].all fun (id, power, pitch) =>
  [true, false].all fun encounter => [true, false].all fun block => printedAttack id power pitch encounter block == some true

-- ELE151–ELE153 reward multiple hits with a one-use attack increase.
-- ELE163–ELE165 wait for the first qualifying hit, including a weapon.
private def tokensOnAttacks (amount : Nat) (quake weapon blocked expires : Bool) : Option Bool := do
  let cost := if quake then 1 else 0
  let body := if quake then Effect.grant (.nextAttack .any) (.addPower (.const amount)) .thisTurn else .nop
  let spell : CardDef :=
    { id := ⟨"simulation-ice-setup-hit-reward"⟩
      front := { name := "Test Ice setup rewarding combat damage", types := [.action], keywords := [.goAgain],
                 defense := some 2, cost := some { resources := cost, actionPoints := 1 }, playEffect := some { body } } }
  let skip := strike "Test initial attack outside Frostbite talents" .earth 2 0 1 2
  let eligible := strike "Test Ice attack qualifying for Frostbite" .ice 2 0 1 2
  let shield := strike "Test defense against the first eligible hit" .ice 0 0 1 8
  let axe : CardDef :=
    { id := ⟨"simulation-ice-chill-eligible-weapon"⟩
      front := { name := "Test qualifying Elemental weapon", types := [.weapon], subtypes := [.oneHanded],
                 supertypes := [.talent .elemental], power := some 2,
                 abilities := [.activated .action true {} [] none false { body := .prim .weaponAttack }] } }
  let (armed, equipped) ← placeCard (board [spell, skip, eligible, shield, axe, token]) payer .weapon axe
  let (held, source) ← placeInHand armed payer spell
  let (withSkip, first) ← placeInHand held payer skip
  let (withEligible, second) ← placeInHand withSkip payer eligible
  let (withLast, third) ← placeInHand withEligible payer eligible
  let (ready, wall) ← placeInHand withLast opponent shield
  let buffed ← runActions ready (play source :: passBoth)
  let observe (state : GameState) (action : Action) (guard : Bool) (used : Bool) :
      Option (GameState × Nat × Bool) := do
    let defending ← runActions state (action :: (passBoth ++ passBoth))
    let link ← defending.combat.bind CombatChain.activeLink?
    let live ← link.attack
    let matchingTalent := [Supertype.talent .ice, .talent .elemental].any link.attackLki.supertypes.contains
    let guarded ← if guard then runActions defending [⟨.player opponent, .defendCard wall⟩] else some defending
    let dealt ← damage guarded
    let finalLink ← dealt.combat.bind CombatChain.activeLink?
    let add := finalLink.hit && state.turn == ready.turn && (quake || (matchingTalent && !used))
    let changed := if add then (execPrim dealt payer live []
      (.createToken (.seated opponent) token.id (if quake then 1 else amount))).1 else dealt
    let finished ← close changed
    return (finished, linkAttackPower defending link, used || add)
  let (once, p1, used1) ← observe buffed (play first) false false
  let chosen := if weapon then (⟨.player payer, .attackWeapon equipped⟩ : Action) else play second
  let (twice, p2, used2) ← observe once chosen blocked used1
  let prior := if expires then { twice.finishTurnEffects with turn := twice.turn + 1 } else twice
  let (done, p3, _) ← observe prior (play third) false used2
  let count (state : GameState) := (state.zone (.player opponent .permanent)).length
  return (buffed.poolOf payer).resources == 4 - cost && p1 == (if quake then 2 + amount else 2) &&
    p2 == 2 && p3 == 2 && count once == (if quake then 1 else 0) &&
    count twice == (if quake then (if blocked then 1 else 2) else if blocked then 0 else amount) &&
    count done == count twice + (if !expires && (quake || blocked) then (if quake then 1 else amount) else 0)

#guard [3, 2, 1].all fun amount => [true, false].all fun quake => [true, false].all fun weapon =>
  [true, false].all fun block => [true, false].all fun expired =>
    tokensOnAttacks amount quake weapon block expired == some true

-- ELE154–ELE156 grant damage power only to the next eligible card,
-- with Dominate attached only if that card's Fusion was paid.
private def weaveIce (amount : Int) (fused elemental : Bool) : Option Bool := do
  let qualifies := strike "Test eligible target for Ice attack grant" (if elemental then .elemental else .ice) 4 0 1 2
  let skip := strike "Test Earth attack skipped by Ice modifier" .earth 2 0 1 2
  let filter := { CardFilter.attackAction with nameIn := [qualifies.front.name] }
  let spell : CardDef :=
    { id := ⟨"simulation-next-ice-attack-gets-dominate"⟩
      front := { name := "Test Ice attack modifier", types := [.action], keywords := [.goAgain],
                 defense := some 2, cost := some { actionPoints := 1 },
                 playEffect := some { body := .grant (.nextCardPlayed filter) (.addPower (.const amount)) .thisTurn } } }
  let proof := strike "Test required Ice material" .ice 1 0 1 1
  let (held, source) ← placeInHand (board [qualifies, skip, spell, proof]) payer spell
  let (withSkip, first) ← placeInHand held payer skip
  let (withEligible, second) ← placeInHand withSkip payer qualifies
  let (withNext, third) ← placeInHand withEligible payer qualifies
  let (withProof, witness) ← placeInHand withNext payer proof
  let (withBlock, wall) ← placeInHand withProof opponent proof
  let (ready, other) ← placeInHand withBlock opponent proof
  let prepared ← runActions ready (play source :: passBoth)
  let earlier ← runActions prepared (play first :: (passBoth ++ passBoth))
  let earlierLink ← earlier.combat.bind CombatChain.activeLink?
  let hit ← damage earlier
  let live ← close hit
  let (paid, _) ← playWithFusion live payer second [.talent .ice] true (if fused then [witness] else [])
  let layer ← (paid.zone .stack).head?
  let info ← paid.layerMeta.get? layer.n
  let grants := fused && info.additionalCostPaid && info.attackPowerBonus > 0
  let modified := if grants then
    { paid with layerMeta := paid.layerMeta.insert layer.n { info with attackKeywords := info.attackKeywords ++ [.dominate] } }
    else paid
  let defending ← runActions modified (passBoth ++ passBoth)
  let link ← defending.combat.bind CombatChain.activeLink?
  let blocked ← runActions defending [⟨.player opponent, .defendCard wall⟩]
  let hit ← damage blocked
  let spent ← close hit
  let later ← runActions spent (play third :: (passBoth ++ passBoth))
  let laterLink ← later.combat.bind CombatChain.activeLink?
  return grants == fused && info.attackPowerBonus == amount && linkAttackPower earlier earlierLink == 2 &&
    live.activeEffects.length == 1 && paid.activeEffects.isEmpty &&
    linkAttackPower defending link == (4 + amount).toNat && linkHasKeyword defending link .dominate == fused &&
    (legalActions blocked).contains ⟨.player opponent, .defendCard other⟩ == !fused &&
    linkAttackPower later laterLink == 4 && !linkHasKeyword later laterLink .dominate

#guard [3, 2, 1].all fun amount => [true, false].all fun fused => [true, false].all fun elemental =>
  weaveIce amount fused elemental == some true

end FabTest.EleIceAttackSimulations
