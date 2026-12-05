module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoSubcardActivations

open Fab FabCards FabTest.CruSimulationFixtures

private def weapon : CardDef :=
  { id := ⟨"fixture-evo-subcard-weapon"⟩
    front := {
      name := "Fixture weapon", types := [.weapon], subtypes := [.wrench], power := some 2
      abilities := [WTR.weaponAttackAbility 2] } }

private def item (name : String) (resources : Nat) (crank : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.item], cost := some { resources }
      keywords := if crank then [.crank] else [] } }

private def cog := item "Fixture cog" 1
private def pricey := item "Fixture costly item" 2
private def crank := item "Fixture crank item" 1 true

private def fixture (cards : List CardDef) : GameState :=
  let game : GameState := {
    config := .ccDuel, cards := ⟨[weapon, cog, pricey, crank, WTR.WTR_225] ++ cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((game.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 8, resources := 20 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def other (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def cast (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: passBoth)

private def withEvo (card sentry : CardDef) (zone : ZoneKind) (slot : Subtype) : Option (GameState × ObjId) := do
  let base : CardDef := {
    id := ⟨"fixture-evo-original-base"⟩
    front := { name := "Fixture Base", types := [.equipment], subtypes := [.base, slot], defense := some 1 } }
  let (s, _) ← placeCard (fixture [card, sentry, base]) payer zone base
  let first ← cast s sentry
  let second ← cast first card
  let [source] := second.zone (.player payer zone) | none
  return (second, source)

private def useMaterial (s : GameState) (source : ObjId) (target : Option ObjId := none) :
    Option (GameState × ObjId) := do
  let [first, _] := activationSubcardChoices s source | none
  let result ← runActions s (act (.activateAbility source 0 (some first) target) :: passBoth)
  return (result, first)

private def paymentAndLimit : Option Bool := do
  let (s, source) ← withEvo EVO.EVO_049_Y EVO.EVO_045_R .legs .legs
  let [first, second] := activationSubcardChoices s source | none
  let pay := act (.activateAbility source 0 (some second))
  let wrong := act (.activateAbility source 0 (some source))
  let skip := act (.activateAbility source 0)
  let (committed, events) ← (step 64 s pay).toOption
  let finished ← runActions committed passBoth
  let secondUse := act (.activateAbility source 0 (some first))
  return (legalActions s).contains pay && !(legalActions s).contains wrong && !(legalActions s).contains skip &&
    events.contains (.destroyed second) && (committed.locate second).isNone &&
    activationSubcardChoices finished source == [first] &&
    !(legalActions finished).contains secondUse &&
    (finished.zone (.player payer .permanent)).any (fun id =>
      (finished.cardDefOf? id).any (·.id == WTR.WTR_225.id))

#guard paymentAndLimit == some true

private def nextWeapon (card sentry : CardDef) (zone : ZoneKind) (slot : Subtype) : Option Bool := do
  let (s, source) ← withEvo card sentry zone slot
  let (s, equipped) ← placeCard s payer .weapon weapon
  let (s, drawId) ← placeCard s payer .deck cog
  let (prepared, _) ← useMaterial s source
  let fire := act (.attackWeapon equipped)
  let attacking ← runActions prepared (fire :: passBoth ++ passBoth)
  let link ← attacking.combat.bind CombatChain.activeLink?
  let hit ← runActions attacking (other .defendDone :: passBoth ++ passBoth)
  let finished ← if card.id == EVO.EVO_034_Y.id then resolveSingleTrigger hit else some hit
  return (prepared.poolOf payer).resources - (attacking.poolOf payer).resources ==
      (if card.id == EVO.EVO_035_Y.id then 1 else 2) &&
    nextWeaponAttackResourceCost finished payer equipped 2 == 2 &&
    linkAttackPower attacking link == (if card.id == EVO.EVO_036_Y.id then 3 else 2) &&
    (finished.locate drawId).isNone == (card.id == EVO.EVO_034_Y.id)

#guard [
  (EVO.EVO_034_Y, EVO.EVO_042_R, ZoneKind.head, Subtype.head),
  (EVO.EVO_035_Y, EVO.EVO_043_R, .chest, .chest),
  (EVO.EVO_036_Y, EVO.EVO_044_R, .arms, .arms)
].all fun (card, sentry, zone, slot) => nextWeapon card sentry zone slot == some true

private def thruster : Option Bool := do
  let (s, source) ← withEvo EVO.EVO_037_Y EVO.EVO_045_R .legs .legs
  let (s, equipped) ← placeCard s payer .weapon weapon
  let (s, untouched) ← placeCard s payer .weapon weapon
  let first ← (activationSubcardChoices s source).head?
  let (s, nonWeapon) ← placeCard s payer .permanent cog
  let invalid := act (.activateAbility source 0 (some first) (some nonWeapon))
  let missing := act (.activateAbility source 0 (some first))
  let (prepared, _) ← useMaterial s source (some equipped)
  let fire := act (.attackWeapon equipped)
  let finish current := runActions current
    (fire :: passBoth ++ passBoth ++ [other .defendDone] ++ passBoth ++ passBoth ++ passBoth)
  let attacked ← finish prepared
  let again ← finish attacked
  return !(legalActions s).contains invalid && !(legalActions s).contains missing &&
    (legalActions attacked).contains fire && !(legalActions again).contains fire &&
    (legalActions again).contains (act (.attackWeapon untouched))

#guard thruster == some true

private def dataMine : Option Bool := do
  let (s, source) ← withEvo EVO.EVO_046_Y EVO.EVO_042_R .head .head
  let (s, bottom) ← placeCard s payer .deck pricey
  let (s, drawn) ← placeCard s payer .deck cog
  let (choice, _) ← useMaterial s source
  let [drawnNew] := choice.zone (.player payer .hand) | none
  let finished ← runActions choice [act (.handToDeckPick drawnNew)]
  let [newTop, oldBottom] := finished.zone (.player payer .deck) | none
  return (choice.locate drawn).isNone && oldBottom == bottom &&
    (finished.cardDefOf? newTop).any (·.id == cog.id) &&
    (finished.zone (.player payer .hand)).isEmpty

#guard dataMine == some true

private def batteryPack : Option Bool := do
  let (s, source) ← withEvo EVO.EVO_047_Y EVO.EVO_043_R .chest .chest
  let (s, eligible) ← placeCard s payer .permanent crank
  let (s, unqualified) ← placeCard s payer .permanent cog
  let (s, opponentCrank) ← placeCard s opponent .permanent crank
  let (choice, _) ← useMaterial s source
  let .chooseModal _ _ _ _ [.prim (.addCounter (.declared chosen) .steam _)] :: _ := choice.pending | none
  let finished ← runActions choice [act (.pickMode 0)]
  return eligible == chosen && (finished.obj? eligible).any (fun obj => obj.counterCount .steam == 1) &&
    [unqualified, opponentCrank].all (fun id => (finished.obj? id).any (fun obj => obj.counterCount .steam == 0))

#guard batteryPack == some true

private def cogspitter (accept : Bool) : Option Bool := do
  let (s, source) ← withEvo EVO.EVO_048_Y EVO.EVO_044_R .arms .arms
  let (s, eligible) ← placeInHand s payer cog
  let (s, excluded) ← placeInHand s payer pricey
  let (choice, used) ← useMaterial s source
  let .chooseShuffleCards _ 1 [candidate] [] false (some options) :: _ := choice.pending | none
  let picked ← if accept then runActions choice [act (.pickShuffleCard (some eligible))] else some choice
  let finished ← runActions picked [act (.pickShuffleCard none)]
  return candidate == eligible && options.mayFail && (finished.locate used).isNone &&
    (finished.locate eligible).isNone == accept && (finished.locate excluded) == some (.player payer .hand) &&
    (finished.zone (.player payer .permanent)).length == (if accept then 1 else 0)

#guard [false, true].all fun yes => cogspitter yes == some true

end FabTest.EvoSubcardActivations
