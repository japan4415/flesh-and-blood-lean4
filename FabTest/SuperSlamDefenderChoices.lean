module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SuperSlamDefenderChoices

open Fab FabCards FabTest.CruSimulationFixtures

private def simple := WTR.WTR_203_R
private def brute : CardDef :=
  { simple with id := ⟨"Fixture Brute attack"⟩, front := { simple.front with supertypes := [.class_ .brute] } }
private def aura : CardDef :=
  { id := ⟨"Fixture aura"⟩, front := { name := "Fixture aura", subtypes := [.aura] } }
private def item : CardDef :=
  { id := ⟨"Fixture item"⟩, front := { name := "Fixture item", subtypes := [.item] } }
private def offActionBlock : CardDef :=
  { id := ⟨"Fixture block"⟩
    front := { name := "Fixture block", types := [.block], defense := some 2 } }
private def arsenalGear : CardDef :=
  { id := ⟨"Fixture expanded arsenal"⟩
    front := {
      name := "Fixture expanded arsenal", types := [.equipment], subtypes := [.head],
      abilities := [.static_ none .self_ .extraArsenalWithFaceUpCard] } }

private def board (cards : List CardDef) (defendingLife : Int := 40) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [simple, brute, aura, item, offActionBlock, arsenalGear, SUP.SUP_241]⟩,
    active := some payer, turn := 7, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent defendingLife).setPool payer { resources := 12, actionPoints := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def play (s : GameState) (card : CardDef) : Option GameState := do
  let (s, hand) ← placeInHand s payer card
  runActions s (act (.playCard hand) :: passBoth)

private def block (s : GameState) (card incoming : CardDef) : Option GameState := do
  let (s, held) ← placeInHand s opponent card
  let played ← play s incoming
  let defending ← runActions played passBoth
  runActions defending [defend (.defendCard held), defend .defendDone]

private def turning (lower : Bool) : Option Bool := do
  let card := SUP.SUP_015_B
  let blocking ← block (board [card] (if lower then 39 else 40)) card simple
  let resolved ← resolveSingleTrigger blocking
  let link ← resolved.combat.bind CombatChain.activeLink?
  return resolved.crowdResponsesThisTurn.contains (opponent, .cheer) == lower &&
    linkTotalDefense resolved link == (if lower then 5 else 2)

#guard [true, false].all fun lower => turning lower == some true

private def cheersOnAttack (card : CardDef) (cheered : Bool) : Option Bool := do
  let s := board [card]
  let s := { s with crowdResponsesThisTurn := if cheered then [(payer, .cheer)] else [] }
  let attacked ← play s card
  let resolved ← resolveSingleTrigger attacked
  return controlledPermanentCount resolved payer SUP.SUP_241.id == (if cheered then 1 else 0)

#guard [SUP.SUP_030_Y, SUP.SUP_031_R, SUP.SUP_032_B].all fun card =>
  [true, false].all fun cheered => cheersOnAttack card cheered == some true

private def defenseChoice (card : CardDef) (giveDefense : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [card]) payer .head arsenalGear
  let (s, held) ← placeInHand s payer simple
  let (s, firstArsenal) ← placeCard s payer .arsenal simple
  let (s, ignoredArsenal) ← placeCard s payer .arsenal brute
  let (s, firstAura) ← placeCard s payer .permanent aura
  let (s, ownItem) ← placeCard s payer .permanent item
  let (s, otherAura) ← placeCard s opponent .permanent aura
  let s := createTokens s payer SUP.SUP_241.id 1
  let token ← (s.zone (.player payer .permanent)).find? fun id => (s.cardDefOf? id).any (·.id == SUP.SUP_241.id)
  let blocking ← block s card simple
  let defenseTarget := ModScope.matchingDefenders { nameIn := [card.front.name] }
  let strength := if giveDefense then
    applyChainLinkMod blocking opponent ⟨0⟩ [] defenseTarget (.addDefense (.const 3)) .thisChainLink
    else blocking
  let choosing ← resolveSingleTrigger strength
  if !giveDefense then return (choosing.locate held).isSome && (choosing.locate firstArsenal).isSome &&
    (choosing.locate firstAura).isSome && (choosing.locate token).isSome
  if card.id == SUP.SUP_030_Y.id then
    let pick := act (.handToDeckPick held)
    let done ← runActions choosing [pick]
    return (legalActions choosing).contains pick && (done.locate held).isNone &&
      (done.zone (.player payer .deck)).length == 1
  if card.id == SUP.SUP_031_R.id then
    let .chooseModal _ _ _ _ modes _ :: _ := choosing.pending | none
    let choice ← modes.findIdx? fun option =>
      match option with
      | .prim (.moveCard (.declared chosen) .deck .bottom false) => chosen == token
      | _ => false
    let pick := act (.pickMode choice)
    let done ← runActions choosing [pick]
    return modes.length == 2 && (legalActions choosing).contains pick && (done.locate token).isNone &&
      (done.locate firstAura).isSome && (done.locate otherAura).isSome && (done.locate ownItem).isSome &&
      (done.zone (.player payer .deck)).isEmpty
  let pick := act (.pickShuffleCard (some firstArsenal))
  let done ← runActions choosing [pick, act (.pickShuffleCard none)]
  return (legalActions choosing).contains pick && (done.locate firstArsenal).isNone &&
    (done.locate ignoredArsenal).isSome && (done.zone (.player payer .deck)).length == 1

#guard [SUP.SUP_030_Y, SUP.SUP_031_R, SUP.SUP_032_B].all fun card =>
  [true, false].all fun enough => defenseChoice card enough == some true

private def willOfTheCrowd (cheered : Bool) : Option Bool := do
  let card := SUP.SUP_035_B
  let s := board [card]
  let s := { s with crowdResponsesThisTurn := if cheered then [(opponent, .cheer)] else [] }
  let (s, will) ← placeInHand s opponent card
  let (s, action) ← placeInHand s opponent simple
  let (s, blocker) ← placeInHand s opponent offActionBlock
  let attacked ← play s simple
  let ready ← runActions attacked passBoth
  let blocked ← runActions ready [defend (.defendCard will), defend (.defendCard action),
    defend (.defendCard blocker), defend .defendDone]
  let done ← resolveSingleTrigger blocked
  let link ← done.combat.bind CombatChain.activeLink?
  let original := (card.front.defense.getD 0 + simple.front.defense.getD 0 + 2).toNat
  return linkTotalDefense done link == original + if cheered then 3 else 0

#guard [true, false].all fun cheered => willOfTheCrowd cheered == some true

private def sit (isBrute : Bool) : Option Bool := do
  let card := SUP.SUP_210_R
  let blocked ← block (board [card]) card (if isBrute then brute else simple)
  let done ← if isBrute then resolveSingleTrigger blocked else some blocked
  let link ← done.combat.bind CombatChain.activeLink?
  return linkTotalDefense done link == (if isBrute then 5 else 2)

#guard [true, false].all fun isBrute => sit isBrute == some true

private def concealed : Option Bool := do
  let card := SUP.SUP_097_B
  let played ← play (board [card]) card
  let jeered ← resolveSingleTrigger played
  let [source] ← some (jeered.zone (.player payer .permanent)) | none
  let attacked ← play jeered simple
  let link ← attacked.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let chosen := act (.activateAbility source 1 (some target))
  let finished ← runActions attacked (chosen :: passBoth)
  let current ← finished.combat.bind CombatChain.activeLink?
  return jeered.crowdResponsesThisTurn.contains (payer, .boo) && (finished.obj? source).any (·.tapped) &&
    linkAttackPower finished current == linkAttackPower attacked link + 1

#guard concealed == some true

end FabTest.SuperSlamDefenderChoices
