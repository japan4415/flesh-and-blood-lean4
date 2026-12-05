module

import FabCards.DTD
import FabCards.PEN
import FabCards.SEA
import FabTest.CruSimulationFixtures
meta import FabCards.DTD
meta import FabCards.PEN
meta import FabCards.SEA
meta import FabTest.CruSimulationFixtures

namespace FabTest.SoulAndGraveyardEntryHistory

open Fab FabCards FabTest.CruSimulationFixtures

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def plain := WTR.WTR_203_R

private def colored (color : ColorStrip) : CardDef := {
  plain with
  id := ⟨"Fixture card"⟩
  front := { plain.front with color := some color } }

private def ally : CardDef :=
  { id := ⟨"Fixture ally"⟩
    front := { name := "Fixture ally", types := [.action], subtypes := [.ally], life := some 2 } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨plain :: ally :: cards⟩, turn := 6, phase := .actionPhase,
    active := some payer, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 9 }

private def putInSoulAndRemove (s : GameState) (owner : PlayerId) (card : CardDef) :
    Option GameState := do
  let (s, id) ← placeInHand s owner card
  let (entered, soul, _) ← putIntoSoul s owner id
  let (departed, _) ← moveObj entered soul (.player owner .graveyard)
  return departed

private def soulAttacks (card : CardDef) (color : ColorStrip) (owner : PlayerId) :
    Option Bool := do
  let blade := DTD.DTD_046
  let charge := colored color
  let (s, sword) ← placeCard (board [blade, card, charge]) payer .weapon blade
  let (s, hand) ← placeInHand s payer card
  let after ← putInSoulAndRemove s owner charge
  let enabled := color == .yellow && owner == payer
  let striking ← runActions after (act (.attackWeapon sword) :: passBoth)
  let link ← striking.combat.bind CombatChain.activeLink?
  return s.colorsEnteredSoulThisTurn.isEmpty &&
    after.colorsEnteredSoulThisTurn.contains (owner, color) &&
    (after.zone (.player owner .soul)).isEmpty &&
    canPlayCard after payer hand == enabled && linkAttackPower striking link == (if enabled then 5 else 0)

#guard [PEN.PEN_183_R, PEN.PEN_184_Y, PEN.PEN_185_B].all fun card =>
  soulAttacks card .yellow payer == some true &&
  soulAttacks card .blue payer == some true &&
  soulAttacks card .yellow opponent == some true

private def graveEntry (owner : PlayerId) (card : CardDef) (gear : CardDef) : Option (GameState × ObjId) := do
  let (s, equipment) ← placeCard (board [gear]) payer .chest gear
  let (s, object) ← placeCard s owner .permanent card
  let (after, _) := destroyObjToGraveyard s object
  let [grave] := after.zone (.player owner .graveyard) | none
  let (moved, _) ← moveObj after grave (.player owner .banished)
  return (moved, equipment)

private def historyDefense (owner : PlayerId) (card : CardDef) (enabled : Bool) : Option Bool := do
  let (casket, source) ← graveEntry owner card PEN.PEN_153
  let (threads, equipment) ← graveEntry owner card SEA.SEA_080
  let result ← if enabled then runActions threads (act (.activateAbility equipment 0) :: passBoth) else some threads
  return objEffectiveDefense casket source == some (if enabled then 2 else 1) &&
    (availableActivations threads payer).contains (equipment, 0, none, none) == enabled &&
    (result.poolOf payer).resources == (if enabled then 10 else 9) &&
    (result.obj? equipment).any (·.tapped == enabled)

#guard historyDefense payer ally true == some true
#guard historyDefense opponent ally false == some true
#guard historyDefense payer plain false == some true

end FabTest.SoulAndGraveyardEntryHistory
