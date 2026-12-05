module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.SmolderingSteel

open Fab FabCards FabTest.CruSimulationFixtures

private def steel := PEN.PEN_251_R
private def frostbite := ELE.ELE_111
private def dagger := WTR.WTR_078
private def blockingCard : CardDef :=
  { id := ⟨"Block Smoldering Steel test"⟩
    front := { name := "Fixture steel block", types := [.action], defense := some 4 } }

private def board : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[steel, frostbite, dagger, blockingCard]⟩, active := some payer,
    turn := 4, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 1, resources := 4 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def banishToReplace (accept : Bool) : Option Bool := do
  let (s, card) ← placeCard board payer .graveyard steel
  let (s, otherCard) ← placeCard s opponent .graveyard steel
  let create := Frame.run opponent otherCard false []
    [.prim (.createToken (.seated payer) frostbite.id 3)]
  let (offered, _) ← (advance 64 { s with pending := create :: s.pending } []).toOption
  let .chooseModal _ _ _ _ choices _ :: _ := offered.pending | none
  let index ← choices.idxOf? (.prim (.banish (.declared card) false))
  let (done, events) ← (step 64 offered (act (.pickMode (if accept then index else 0)))).toOption
  let frost := (done.zone (.player payer .permanent)).countP fun id =>
    (done.cardDefOf? id).any (·.id == frostbite.id)
  let frostbiteCreated (event : Event) : Bool := match event with
    | .tokenCreated creator recipient id => creator == opponent && recipient == payer && id == frostbite.id
    | _ => false
  return steel.wfBool && choices.length == 2 && frost == (if accept then 0 else 3) &&
    (done.locate otherCard).isSome && (done.locate card).isNone == accept &&
    events.countP frostbiteCreated == frost

private def hit (prevented : Bool) : Option Bool := do
  let (s, blade) ← placeCard board payer .weapon dagger
  let (s, reaction) ← placeInHand s payer steel
  let (s, block) ← placeInHand s opponent blockingCard
  let defending ← runActions s (act (.attackWeapon blade) :: passBoth ++ passBoth)
  let blocked ← if prevented then runActions defending [defend (.defendCard block)] else some defending
  let ready ← runActions blocked (defend .defendDone :: passBoth)
  let link ← ready.combat.bind CombatChain.activeLink?
  let aiming ← runActions ready [act (.playCard reaction)]
  let boosted ← runActions aiming passBoth
  let active ← boosted.combat.bind CombatChain.activeLink?
  let damage ← runActions boosted passBoth
  let done ← if prevented then some damage else resolveSingleTrigger damage
  return linkAttackPower boosted active == linkAttackPower ready link + 1 &&
    done.lifeOf opponent == (if prevented then 20 else 20 - linkAttackPower boosted active - 1)

#guard banishToReplace true == some true
#guard banishToReplace false == some true
#guard hit true == some true
#guard hit false == some true

end FabTest.SmolderingSteel
