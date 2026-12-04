module

import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.HelmOfSafeHaven

open Fab FabCards FabTest.CruSimulationFixtures

private def helm := PEN.PEN_314

private def attack (name : String) (overpower : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front :=
      { name, types := [.action], subtypes := [.attack], cost := some { actionPoints := 1 }
        power := some 5, defense := some 3, keywords := if overpower then [.overpower] else [] } }

private def nonAttack : CardDef :=
  { id := ⟨"Safe Haven test instant"⟩
    front := { name := "Safe Haven test instant", types := [.instant] } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def scenario (matching overpower : Bool) : Option Bool := do
  let threat := attack "Safe Haven test attacker" overpower
  let extra := attack "Safe Haven test extra defense"
  let revealed := if matching then extra else nonAttack
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[helm, threat, extra, nonAttack]⟩, active := some payer,
    turn := 3, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  let s := ((initial.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, armor) ← placeCard s opponent .head helm
  let (s, deckTop) ← placeCard s opponent .deck revealed
  let (s, discard) ← placeInHand s opponent nonAttack
  let (s, spare) ← placeInHand s opponent nonAttack
  let (s, existing) ← if overpower then placeInHand s opponent extra else some (s, ⟨0⟩)
  let (s, source) ← placeInHand s payer threat
  let opening ← runActions s (act (.playCard source) :: passBoth ++ passBoth)
  let guards := if overpower then [defend (.defendCard existing)] else []
  let blocking ← runActions opening (guards ++ [defend (.defendCard armor), defend .defendDone])
  let [trigger] := blocking.pendingTriggers | none
  let picking ← runActions blocking [act (.pickTriggerStart payer), defend (.pickTrigger trigger.id), act .pass]
  let (resolution, events) ← (step 64 picking (defend .pass)).toOption
  let settled ← if matching then runActions resolution [defend (.pickDiscardCard discard)] else some resolution
  let link ← settled.combat.bind CombatChain.activeLink?
  return helm.wfBool && helm.front.keywords.contains .bladeBreak &&
    events.contains (.revealed opponent deckTop revealed.id) &&
    link.defending.length == 1 + (if overpower || matching then 1 else 0) &&
    (settled.zone (.player opponent .deck)).contains deckTop == (!matching || overpower) &&
    (settled.zone (.player opponent .hand)).contains spare &&
    (settled.zone (.player opponent .hand)).contains discard == !matching

#guard scenario true false == some true
#guard scenario true true == some true
#guard scenario false false == some true

end FabTest.HelmOfSafeHaven
