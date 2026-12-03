module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.TalentBondRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def third : PlayerId := ⟨2⟩

private def payment (talent : Talent) : CardDef :=
  { id := ⟨s!"Bond payment {repr talent}"⟩
    front := {
      name := s!"Bond payment {repr talent}", types := [.action], supertypes := [.talent talent]
      color := some .blue, pitch := some 3, defense := some 6 } }

private def bow : CardDef :=
  { id := ⟨"Bond test bow"⟩
    front := { name := "Bond test bow", types := [.weapon], subtypes := [.bow] } }

private def board (played : CardDef) (talent : Talent) (multi pitch : Bool) : GameState :=
  let config := if multi then { GameConfig.ccDuel with format := .upf, mode := .upf 3 } else .ccDuel
  let players := if multi then [payer, opponent, third] else [payer, opponent]
  let s : GameState := {
    config, turnOrder := players, active := some payer, turn := 4, phase := .actionPhase
    pending := [.priority payer 0]
    cards := ⟨[played, payment talent, bow, ELE.ELE_109, ARC.runechantToken, DYN.DYN_243]⟩ }
  let s := players.foldl (fun next player => next.setLife player 40) s
  s.setPool payer { resources := if pitch then 0 else 1, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def passAll (multi : Bool) : List Action :=
  passBoth ++ (if multi then [⟨.player third, .pass⟩] else [])

private def cast (card : CardDef) (talent : Talent) (multi pitch : Bool) : Option GameState := do
  let (s, id) ← placeInHand (board card talent multi pitch) payer card
  let (s, permitted) ← placeInHand s payer (payment talent)
  let (s, _) ← placeCard s payer .pitch (payment talent)
  let fees := if pitch then [act (.pitchCard permitted)] else []
  runActions s (act (.playCard id) :: fees ++ passAll multi)

private def tide (talent : Talent) (pitch : Bool) : Option Bool := do
  let card := PEN.PEN_203_R
  let settled ← cast card talent false pitch
  let earthBond := pitch && talent == .earth
  let runes := ARC.runechantToken.id
  let effect := Frame.run payer ⟨0⟩ false [] [
    .prim (.createToken .controller ELE.ELE_109.id 0),
    .prim (.createToken .controller runes 2),
    .prim (.createToken (.seated opponent) DYN.DYN_243.id 1),
    .prim (.createToken (.seated opponent) ELE.ELE_109.id 1)]
  let enemyCreates := Frame.run opponent ⟨1⟩ false [] [.prim (.createToken .controller runes 1)]
  let (done, _) ← (advance 64 { settled with pending := effect :: enemyCreates :: settled.pending } []).toOption
  return card.wfBool && controlledPermanentCount settled payer ELE.ELE_109.id == (if earthBond then 2 else 0) &&
    controlledPermanentCount done payer ELE.ELE_109.id == (if earthBond then 2 else 0) &&
    controlledPermanentCount done payer runes == 3 && controlledPermanentCount done opponent runes == 1 &&
    controlledPermanentCount done opponent ELE.ELE_109.id == 2 &&
    controlledPermanentCount done opponent DYN.DYN_243.id == 1

#guard [false, true].all fun pitch => [Talent.earth, .ice].all fun talent => tide talent pitch == some true

private def veil (talent : Talent) (pitch : Bool) : Option Bool := do
  let card := PEN.PEN_204_R
  let settled ← cast card talent true pitch
  let bonded := pitch && talent == .lightning
  let hit := Frame.run opponent ⟨1⟩ false [] [
    .prim (.dealDamage .generic (.seated payer) (.const 2)),
    .prim (.dealDamage .arcane (.seated payer) (.const 3))]
  let (done, _) ← (advance 64 { settled with pending := hit :: settled.pending } []).toOption
  return card.wfBool && settled.lifeOf opponent == (if bonded then 39 else 40) &&
    settled.lifeOf third == (if bonded then 39 else 40) && done.lifeOf payer == 39

#guard [false, true].all fun pitch => [Talent.lightning, .ice].all fun talent => veil talent pitch == some true

private def bend (talent : Talent) (block : Bool) : Option Bool := do
  let card := PEN.PEN_202_R
  let (s, _) ← placeCard (board card talent false true) payer .weapon bow
  let (s, arrow) ← placeCard s payer .arsenal card
  let (s, resource) ← placeInHand s payer (payment talent)
  let (s, guardCard) ← placeInHand s opponent (payment talent)
  let declared ← runActions s ([act (.playCard arrow), act (.pitchCard resource)] ++ passBoth)
  let attacking ← resolveSingleTrigger declared
  let link ← attacking.combat.bind CombatChain.activeLink?
  let blocks : List Action := if block then [⟨.player opponent, .defendCard guardCard⟩] else []
  let settled ← runActions attacking (passBoth ++ blocks ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth)
  return card.wfBool && linkAttackPower attacking link == 5 &&
    linkHasKeyword attacking link .goAgain == (talent == .lightning) &&
    settled.lifeOf opponent == (if block then 40 else 34)

#guard [false, true].all fun block => [Talent.lightning, .ice].all fun talent => bend talent block == some true

end FabTest.TalentBondRewards
