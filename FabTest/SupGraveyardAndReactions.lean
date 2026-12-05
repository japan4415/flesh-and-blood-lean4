module

import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.SupGraveyardAndReactions

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (power : Int) : CardDef :=
  let name := "Super Slam fixture attack " ++ toString power
  { id := ⟨name⟩
    front := {
      name
      types := [.action]
      subtypes := [.attack]
      cost := some { actionPoints := 1 }
      power := some power
      defense := some 3 } }

private def block : CardDef :=
  { id := ⟨"Super Slam fixture block"⟩
    front := { name := "Fixture block", types := [.block], defense := some 3 } }

private def weapon (subtype : Subtype) : CardDef :=
  { id := ⟨"Super Slam fixture weapon"⟩
    front := {
      name := "Fixture weapon"
      types := [.weapon]
      subtypes := [subtype, .oneHanded]
      power := some 2
      abilities := [WTR.weaponAttackAbility 0] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[attack 6, attack 5, block, HVY.Meta.HVY_091_meta,
        HVY.HVY_134, TCC.TCC_105, TCC.TCC_107] ++ cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 2, resources := 3 }

private def act (choice : ActionKind) : Action := ⟨.player payer, choice⟩

private def topIs (s : GameState) (card : CardDef) : Bool :=
  ((s.zone (.player payer .deck)).head?.bind s.cardDefOf?).any (·.id == card.id)

private def helm : Option Bool := do
  let card := SUP.SUP_211
  let (s, source) ← placeCard (board [card]) payer .head card
  let (s, target) ← placeCard s payer .graveyard (attack 5)
  let (s, wrongType) ← placeCard s payer .graveyard block
  let (s, rival) ← placeCard s opponent .graveyard (attack 6)
  let (s, _) ← placeCard s payer .deck block
  let activate (id : ObjId) := act (.activateAbility source 0 (some id))
  let offered := legalActions s
  let result ← runActions s (activate target :: passBoth)
  return card.wfBool && !offered.contains (activate wrongType) && !offered.contains (activate rival) &&
    (result.poolOf payer).resources == 0 && result.locate source == none &&
    topIs result (attack 5) && result.locate wrongType == some (.player payer .graveyard)

#guard helm == some true

private def boneyard (eligible : Bool) : Option Bool := do
  let card := SUP.SUP_139_B
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, low) ← placeCard s payer .graveyard (attack 5)
  let (s, high) ← if eligible then placeCard s payer .graveyard (attack 6)
    else placeCard s opponent .graveyard (attack 6)
  let (s, _) ← placeCard s payer .deck block
  let offered ← runActions s (act (.playCard source) :: passBoth)
  let pick (id : Option ObjId) := act (.pickShuffleCard id)
  let result ← if eligible then runActions offered [pick (some high), pick none] else some offered
  return card.wfBool && !(legalActions offered).contains (pick (some low)) &&
    !(legalActions offered).contains (pick none) && topIs result (if eligible then attack 6 else block) &&
    controlledPermanentCount result payer TCC.TCC_107.id == 1

#guard [true, false].all fun eligible => boneyard eligible == some true

private def showboating (controlledByCaster : Bool) : Option Bool := do
  let card := SUP.SUP_096_B
  let (s, source) ← placeInHand (board [card]) payer card
  let (s, attacker) ← placeInHand s payer (attack 6)
  let (s, defender) ← placeInHand s opponent block
  let defending ← runActions s (act (.playCard attacker) :: passBoth ++ passBoth)
  let reacting ← runActions defending ([⟨.player opponent, .defendCard defender⟩,
    ⟨.player opponent, .defendDone⟩] ++ passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let id ← link.defending.head?
  let reacting := if controlledByCaster then
      updateSingleObject reacting id (fun object => { object with controller := payer })
    else reacting
  let result ← runActions reacting (act (.playCard source) :: passBoth)
  return card.wfBool && controlledPermanentCount result payer TCC.TCC_105.id ==
    (if controlledByCaster then 0 else 1)

#guard [true, false].all fun controlledByCaster => showboating controlledByCaster == some true

private def followsBlade (subtype : Subtype) (hit : Bool) : Option Bool := do
  let card := SUP.SUP_252_Y
  let blade := weapon subtype
  let (s, _) ← placeCard (board [blade, card]) payer .hero HVY.Meta.HVY_091_meta
  let (s, source) ← placeInHand s payer card
  let (s, attacker) ← placeCard s payer .weapon blade
  let (s, defender) ← placeInHand s opponent block
  let defending ← runActions s (act (.attackWeapon attacker) :: passBoth ++ passBoth)
  let reacting ← runActions defending ((if hit then [] else [⟨.player opponent, .defendCard defender⟩]) ++
    [⟨.player opponent, .defendDone⟩] ++ passBoth)
  let play := act (.playCard source)
  if subtype != .sword then return !(legalActions reacting).contains play
  let modified ← runActions reacting (play :: passBoth)
  let modifiedLink ← modified.combat.bind CombatChain.activeLink?
  let damage ← runActions modified passBoth
  let result ← if hit then resolveSingleTrigger damage else some damage
  return card.wfBool && linkHasKeyword modified modifiedLink .goAgain &&
    controlledPermanentCount result payer HVY.HVY_134.id == (if hit then 1 else 0)

#guard followsBlade .dagger true == some true
#guard [true, false].all fun hit => followsBlade .sword hit == some true

end FabTest.SupGraveyardAndReactions
