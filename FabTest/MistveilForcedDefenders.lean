module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilForcedDefenders

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (keywords : List KeywordInst := []) : CardDef :=
  { id := ⟨"Forced Defender Attack Fixture"⟩, front := {
      name := "Fixture Attack", types := [.action], subtypes := [.attack], supertypes := [.class_ .assassin]
      power := some 4, defense := some 3, keywords, cost := some { actionPoints := 1 } } }

private def candidate (name : String) (color : ColorStrip) (defense : Option Int) : CardDef :=
  { id := ⟨name⟩, front := {
      name, color := some color, types := [.action], defense, cost := some { actionPoints := 1 } } }

private def blueCard : CardDef := candidate "Blue Fixture" .blue none
private def redCard : CardDef := candidate "Red Fixture" .red (some 2)
private def yellowCard : CardDef := candidate "Yellow Fixture" .yellow (some 3)
private def filler : CardDef := candidate "Filler Fixture" .red (some 1)

private def board (strike effect : CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[strike, effect, blueCard, redCard, yellowCard, filler]⟩
    active := some payer, phase := .actionPhase, turn := 3, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1, resources := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (card : Option ObjId) : Action := act (.pickShuffleCard card)

private def select (s : GameState) (id : ObjId) : Option GameState := do
  let chosen ← runActions s [pick (some id)]
  match chosen.pending with
  | .chooseShuffleCards .. :: _ =>
    if (legalFrameActions chosen).contains (pick none) then runActions chosen [pick none] else some chosen
  | _ => some chosen

private def attackReaction (s : GameState) (attacker : ObjId) (block : Option ObjId) :
    Option GameState := do
  let declaring ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  runActions declaring (
    (block.toList.map (fun id => ⟨.player opponent, .defendCard id⟩)) ++
    [⟨.player opponent, .defendDone⟩] ++ passBoth)

private def siren (dominate : Bool) : Option Bool := do
  let strike := attack (if dominate then [.dominate] else [])
  let trick := MST.MST_009_R
  let (s, strikeId) ← placeInHand (board strike trick) payer strike
  let (s, card) ← placeInHand s payer trick
  let (s, drew) ← placeCard s payer .deck filler
  let (s, blueId) ← placeInHand s opponent blueCard
  let (s, redId) ← placeInHand s opponent redCard
  let (s, other) ← placeInHand s opponent yellowCard
  let reaction ← attackReaction s strikeId (if dominate then some redId else none)
  let inspecting ← runActions reaction (act (.playCard card) :: passBoth)
  let .chooseShuffleCards owner 1 options [] false (some details) :: _ := inspecting.pending | none
  let resolved ← select inspecting blueId
  let link ← resolved.combat.bind CombatChain.activeLink?
  let recruited := link.defending.any fun id => (resolved.cardDefOf? id).any (·.id == blueCard.id)
  return trick.wfBool && owner == payer && options == [blueId] &&
    (details.viewedCards.getD []).contains other && recruited == !dominate &&
    (resolved.zone (.player payer .deck)).contains drew == dominate &&
    (resolved.zone (.player payer .hand)).length == (if dominate then 0 else 1)

private def intimate (card : CardDef) (lookCount : Nat) (blue blocked : Bool) : Option Bool := do
  let strike := attack (if blocked then [.overpower] else [])
  let (s, strikeId) ← placeInHand (board strike card) payer strike
  let (s, trick) ← placeInHand s payer card
  let (s, existing) ← placeInHand s opponent filler
  let (s, bottom) ← placeCard s opponent .deck filler
  let (s, last) ← placeCard s opponent .deck yellowCard
  let (s, next) ← placeCard s opponent .deck redCard
  let (s, first) ← placeCard s opponent .deck blueCard
  let reaction ← attackReaction s strikeId (if blocked then some existing else none)
  let attackId ← reaction.combat.bind CombatChain.activeLink? >>= (·.attack)
  let inspecting ← runActions reaction ([act (.playCard trick), act (.pickObjectTarget attackId)] ++ passBoth)
  let .chooseShuffleCards owner 1 options [] false (some choice) :: _ := inspecting.pending | none
  let picked := if blue then first else next
  let ordered ← select inspecting picked
  let expected := ([first, next, last, bottom].take lookCount).erase picked
  let requested := match ordered.pending with
    | .chooseShuffleCards _ _ candidates [] false _ :: _ => candidates
    | _ => []
  let resolution ← if requested.isEmpty then some ordered else
    runActions ordered (expected.reverse.map (pick ∘ some) ++ [pick none])
  let link ← resolution.combat.bind CombatChain.activeLink?
  let chosenCard := if blue then blueCard else redCard
  let selectedDefense ← if blocked then some true else do
    let id ← link.defending.find? fun id => (resolution.cardDefOf? id).any (·.id == chosenCard.id)
    pure ((resolution.characteristics id).any (fun c => c.baseDefense == some (if blue then 0 else 2)))
  return card.wfBool && owner == payer &&
    options == [first, next, last, bottom].take lookCount && choice.viewedCards == some options &&
    (requested == expected || expected.length ≤ 1) &&
    (resolution.zone (.player opponent .deck)).take expected.length == expected.reverse &&
    (resolution.zone (.player opponent .deck)).contains picked == blocked &&
    linkAttackPower resolution link == 5 && selectedDefense

#guard siren false == some true
#guard siren true == some true
#guard intimate MST.MST_017_R 4 true false == some true
#guard intimate MST.MST_018_Y 3 false false == some true
#guard intimate MST.MST_019_B 2 true false == some true
#guard intimate MST.MST_017_R 4 true true == some true

end FabTest.MistveilForcedDefenders
