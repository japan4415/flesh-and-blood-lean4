module

import FabCards.HNT
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackPaymentAndArrows

open Fab FabCards FabTest.CruSimulationFixtures

private def namedHero (arakni : Bool) : CardDef :=
  let name := if arakni then "Arakni, Payment Fixture" else "Payment Fixture Hero"
  { id := ⟨name⟩, front := { name, types := [.hero], life := some 20 } }

private def strike (cost : Nat := 1) (arrow : Bool := false) : CardDef :=
  let name := if arrow then "Payment fixture arrow" else "Payment fixture attack"
  { id := ⟨name⟩
    front := { name, types := [.action], subtypes := if arrow then [.attack, .arrow] else [.attack]
               cost := some { actionPoints := 1, resources := cost }, power := some 3 } }

private def blade : CardDef :=
  { id := ⟨"heart-payment-blade"⟩
    front := { name := "Payment fixture sword", types := [.weapon], subtypes := [.sword, .oneHanded]
               power := some 3, abilities := [WTR.weaponAttackAbility 1] } }

private def ally : CardDef :=
  { id := ⟨"heart-payment-ally"⟩
    front := { name := "Payment fixture ally", types := [.action], subtypes := [.ally]
               life := some 5, power := some 3,
               abilities := [.activated .action false { actionPoints := 1, resources := 1 } [] none false {
                 body := .prim .allyAttack }] } }

private def bow : CardDef :=
  { id := ⟨"bolt-damage-bow"⟩
    front := { name := "Bolt fixture bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState :=
    { cards := ⟨cards⟩, config := .ccDuel, active := some payer, phase := .actionPhase
      turn := 3, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 20).setLife opponent 20).setPool payer { actionPoints := 2, resources := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def hasHeartDiscount (s : GameState) : Bool :=
  s.activeEffects.any fun effect =>
    effect.target == .player payer && effect.op == .discountNextAttackTargetingHeroName "Arakni" 1

private def heart (kind : Nat) (arakni attackAlly free : Bool) : Option Bool := do
  let hero := namedHero arakni
  let attack := strike (if free then 0 else 1)
  let equipment := HNT.HNT_145
  let (s, chest) ← placeCard (board [hero, attack, blade, ally, equipment]) payer .chest equipment
  let (s, _) ← placeCard s opponent .hero hero
  let (s, target) ← placeCard s opponent .permanent ally
  let (s, swinger) ← match kind with
    | 0 => placeInHand s payer attack
    | 1 => placeCard s payer .weapon blade
    | _ => placeCard s payer .permanent ally
  let funded ← runActions s (act (.activateAbility chest 0) :: passBoth)
  let start := match kind with
    | 0 => ActionKind.playCard swinger
    | 1 => ActionKind.attackWeapon swinger
    | _ => ActionKind.activateAbility swinger 0
  let picking ← runActions funded [act start]
  let selection := if attackAlly then ActionKind.pickObjectTarget target else .pickHeroTarget opponent
  let paid ← runActions picking [act selection]
  let linked ← runActions paid passBoth
  let link ← linked.combat.bind CombatChain.activeLink?
  let used := arakni && !attackAlly
  return equipment.wfBool && (funded.locate chest).isNone && hasHeartDiscount funded &&
    !hasHeartDiscount funded.finishTurnEffects && hasHeartDiscount paid == !used &&
    (paid.poolOf payer).resources == (if used || (kind == 0 && free) then 1 else 0) &&
    link.targetsHero == !attackAlly && (paid.poolOf payer).actionPoints == 1

#guard [0, 1, 2].all fun kind => [true, false].all fun arakni =>
  [true, false].all fun attackAlly => heart kind arakni attackAlly false == some true

#guard heart 0 true false true == some true

private def bolt (isArrow raised : Bool) : Option Bool := do
  let attack := strike 0 isArrow
  let equipment := PEN.PEN_082
  let (s, boots) ← placeCard (board [attack, equipment, bow]) payer .legs equipment
  let (s, _) ← placeCard s payer .weapon bow
  let (s, id) ← placeCard s payer (if isArrow then .arsenal else .hand) attack
  let afterDeclaring ← runActions s (act (.playCard id) :: (passBoth ++ passBoth))
  let reacting ← runActions afterDeclaring (⟨.player opponent, .defendDone⟩ :: passBoth)
  let link ← reacting.combat.bind CombatChain.activeLink?
  let target ← link.attack
  let ready := if raised then
    applyChainLinkMod reacting payer target [] (.obj (.declared target)) (.addPower (.const 1)) .thisChainLink
    else reacting
  let useBoots := act (.activateAbility boots 0 (some target))
  let allowed := isArrow && raised
  let settled ← if allowed then runActions ready (useBoots :: passBoth) else some ready
  let link ← settled.combat.bind CombatChain.activeLink?
  return equipment.wfBool && (legalActions ready).contains useBoots == allowed &&
    (settled.locate boots).isNone == allowed && linkHasKeyword settled link .goAgain == allowed

#guard [false, true].all fun arrow => [false, true].all fun raised => bolt arrow raised == some true

end FabTest.AttackPaymentAndArrows
