module

import FabCards.EVO
import FabCards.TCC
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabCards.TCC
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoBreakers

open Fab FabCards FabTest.CruSimulationFixtures

private def driver := ARC.ARC_036_R
private def driverToken := EVO.EVO_234
private def attack : CardDef := {
  id := ⟨"Breaker test attack"⟩,
  front := {
    name := "Test Boost Attack", types := [.action], subtypes := [.attack],
    supertypes := [.class_ .mechanologist], cost := some { actionPoints := 1 },
    power := some 3, keywords := [.boost] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def choose (s : GameState) (eligible : Effect → Bool) : Option GameState := do
  let .chooseModal _ _ _ _ options _ :: _ := s.pending | none
  let index ← options.findIdx? eligible
  runActions s [act (.pickMode index)]

private def equip (card base : CardDef) (slot : EquipSlot) (count : Nat) : Option (GameState × ObjId) := do
  let s : GameState := {
    config := .ccDuel, cards := ⟨[card, base, driver, driverToken, attack, WTR.WTR_225]⟩,
    turn := 4, active := some payer, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, _) ← placeCard s payer slot.zoneKind base
  let (s, _) ← placeCard s opponent .permanent driver
  let (s, token) ← addObject s (.player payer .permanent) (enteringToken s payer driverToken.id false)
  let (s, stacked) ← addObject s .stack {
    kind := .card ⟨s.nextId⟩ driver.id, owner := payer, controller := payer, timestamp := ⟨0⟩ }
  let (s, spell) ← placeInHand s payer card
  let selecting ← runActions s (act (.playCard spell) :: passBoth)
  let picks := [stacked, token].take count
  let nominated ← picks.foldlM (fun state material => choose state fun
    | .prim (.equipmentOperation (.chooseEvoBreakerMaterials _ selected)) => selected.getLast? == some material
    | _ => false) selecting
  let equipped ← choose nominated fun
    | .prim (.equipmentOperation (.equipEvoBreaker _ selected)) => selected == picks
    | _ => false
  let host ← (equipped.zone (.player payer slot.zoneKind)).head?
  if !(equipped.cardDefOf? host).any (·.id == card.id) then none else
    some (equipped, host)

private def shield : Option Bool := do
  let (equipped, host) ← equip EVO.EVO_031_R TCC.TCC_004 .chest 2
  let children := evoBreakerSubcards equipped host
  let shielded := (applyDamageWithPrevention equipped payer .physical 3).1
  let harmed := (applyDamageWithPrevention shielded payer .physical 3).1
  return equipped.locate host == some (.player payer .chest) &&
    equipped.zone .stack == [] && children.length == 3 &&
    (equipped.obj? host).any (·.tokenMaterials == [driverToken.id]) &&
    shielded.lifeOf payer == 30 && harmed.lifeOf payer == 27

private def boost (s : GameState) : Option GameState := do
  let (s, _) ← placeCard s payer .deck driver
  let (s, id) ← placeInHand s payer attack
  let boosted ← runActions s [act (.playCard id), act (.pickMay true)]
  resolveSingleTrigger boosted

private def reward (card base : CardDef) (slot : EquipSlot) (accept : Bool) : Option Bool := do
  let (s, host) ← equip card base slot 2
  let choosing ← boost s
  let done ← choose choosing fun effect =>
    if !accept then effect == .nop else
      match effect with
      | .prim (.equipmentOperation (.useEvoBreakerMaterial _ (some (.token 0)))) => true
      | _ => false
  let inArena := (done.zone (.player payer .permanent)).any fun id =>
    (done.cardDefOf? id).any (·.id == WTR.WTR_225.id)
  let power := if slot == .arms then do
    let attacking ← runActions done passBoth
    let link ← attacking.combat.bind CombatChain.activeLink?
    some (linkAttackPower attacking link == (if accept then 5 else 3))
    else some true
  return card.wfBool && power == some true &&
    (done.obj? host).any (fun object => object.tokenMaterials.isEmpty == accept) &&
    (done.poolOf payer).resources == (if accept && slot == .chest then 2 else 0) &&
    inArena == (accept && slot == .legs)

private def recycle : Option Bool := do
  let (s, host) ← equip EVO.EVO_030_R TCC.TCC_003 .head 2
  let (s, first) ← placeCard s payer .banished attack
  let (s, second) ← placeCard s payer .banished attack
  let choosing ← boost s
  let material ← (activationSubcardChoices choosing host).head?
  let chooseCards ← choose choosing fun
    | .prim (.equipmentOperation (.useEvoBreakerMaterial _ (some (.physical id)))) => id == material
    | _ => false
  let target (id : ObjId) := act (.pickShuffleCard (some id))
  let half ← runActions chooseCards [target first]
  let shuffling ← runActions half [target second, act (.pickShuffleCard none)]
  let deck := shuffling.zone (.player payer .deck)
  let done ← runActions shuffling [⟨.chance, .shuffleOrder deck.reverse⟩]
  return EVO.EVO_030_R.wfBool && !(legalActions half).contains (act (.pickShuffleCard none)) &&
    (done.zone (.player payer .banished)).length == 1 &&
    (done.zone (.player payer .deck)).length == 2 &&
    (activationSubcardChoices done host).length == 1

#guard shield == some true
#guard [false, true].all fun accept =>
  reward EVO.EVO_031_R TCC.TCC_004 .chest accept == some true &&
  reward EVO.EVO_032_R TCC.TCC_005 .arms accept == some true &&
  reward EVO.EVO_033_R TCC.TCC_006 .legs accept == some true
#guard recycle == some true

end FabTest.EvoBreakers
