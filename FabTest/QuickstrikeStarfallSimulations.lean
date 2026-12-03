module

import FabCards.OMN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabTest.CruSimulationFixtures

namespace FabTest.QuickstrikeStarfallSimulations

open Fab FabCards FabTest.CruSimulationFixtures

private def blade := WTR.WTR_078
private def flow := OMN.OMN_203
private def ponder := DYN.DYN_244
private def lightning := ELE.ELE_110
private def filler := WTR.WTR_203_R

private def hero (isLightning : Bool) : CardDef :=
  { id := ⟨"fixture-quickstrike-hero"⟩
    front := {
      name := "Fixture hero", types := [.hero], life := some 40, intellect := some 4
      supertypes := if isLightning then [.talent .lightning] else [.generic] } }

private def instant : CardDef :=
  { id := ⟨"fixture-starfall-instant"⟩
    front := { name := "Fixture instant", types := [.instant], playEffect := some { body := .nop } } }

private def staff : CardDef :=
  { id := ⟨"fixture-starfall-staff"⟩
    front := { name := "Fixture staff", types := [.weapon], subtypes := [.staff, .twoHanded] } }

private def game (cards : List CardDef) : GameState :=
  let initial : GameState := {
    config := .ccDuel, cards := ⟨[blade, flow, ponder, lightning, filler, instant, staff] ++ cards⟩,
    active := some payer, turn := 5, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((initial.setLife payer 35).setLife opponent 40).setPool payer { actionPoints := 4, resources := 18 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def cast (s : GameState) (card : CardDef) (targets : List Action := []) : Option GameState := do
  let (ready, id) ← placeInHand s payer card
  runActions ready (act (.playCard id) :: targets ++ passBoth)

private def goAgain (s : GameState) : GameState :=
  applyChainLinkMod s payer ⟨0⟩ [] (.nextAttack .any) (.grantKeyword .goAgain) .thisTurn

private def fight (s : GameState) : Option GameState :=
  runActions s (passBoth ++ [defend .defendDone] ++ passBoth ++ passBoth)

private def countTokens (s : GameState) (token : CardDef) : Nat :=
  (s.zone (.player payer .permanent)).countP fun id => (s.cardDefOf? id).any (·.id == token.id)

private def tokenStrike (card token : CardDef) (bonus : Nat) (grant prevent : Bool) : Option Bool := do
  let s := game [card]
  let s := if grant then goAgain s else s
  let ready := if prevent then
    (execPrim s opponent ⟨12⟩ [] (.preventNextDamage .controller (.const 1) .thisTurn (some .arcane))).1
    else s
  let attacking ← cast ready card
  let link ← attacking.combat.bind CombatChain.activeLink?
  let struck ← if grant then resolveSingleTrigger attacking else some attacking
  let rewarded ← if grant && !prevent then resolveSingleTrigger struck else some struck
  let hit ← fight rewarded
  let done ← if grant && !prevent then some hit else resolveSingleTrigger hit
  return (struck.lifeOf opponent == if grant && !prevent then 39 else 40) &&
    linkAttackPower attacking link == (card.front.power.getD 0).toNat + (if grant then bonus else 0) &&
    countTokens rewarded token == (if grant && !prevent then 1 else 0) &&
    countTokens done token == 1 && done.pendingTriggers.isEmpty

#guard [
  (OMN.OMN_053_Y, lightning, 1), (OMN.OMN_055_Y, ponder, 1), (OMN.OMN_071_R, flow, 0),
  (OMN.OMN_072_Y, flow, 0), (OMN.OMN_073_B, flow, 0) ].all fun (card, token, bonus) =>
    [false, true].all fun grant => [false, true].all fun prevent =>
      tokenStrike card token bonus grant prevent == some true

private def tempest : Option Bool := do
  let card := OMN.OMN_051_R
  let (s, discarded) ← placeInHand (goAgain (game [card])) opponent filler
  let (s, survivor) ← placeInHand s opponent filler
  let attacking ← cast s card
  let damaging ← resolveSingleTrigger attacking
  let choosing ← resolveSingleTrigger damaging
  let resolved ← runActions choosing [defend (.pickDiscardCard discarded)]
  let hit ← fight resolved
  return (hit.locate discarded).isNone && hit.locate survivor == some (.player opponent .hand) &&
    hit.pendingTriggers.isEmpty

#guard tempest == some true

private def electryn (accept : Bool) : Option Bool := do
  let card := OMN.OMN_054_Y
  let (s, spell) ← placeCard (goAgain (game [card])) payer .graveyard instant
  let (s, action) ← placeCard s payer .graveyard filler
  let attacked ← cast s card
  let struck ← resolveSingleTrigger attacked
  let choosing ← resolveSingleTrigger struck
  let selected ← if accept then runActions choosing [act (.pickShuffleCard (some spell))] else some choosing
  let done ← runActions selected [act (.pickShuffleCard none)]
  return (done.locate spell).isNone == accept && done.locate action == some (.player payer .graveyard) &&
    (done.zone (.player payer .deck)).length == (if accept then 1 else 0)

#guard [false, true].all fun accept => electryn accept == some true

private def stunning (card : CardDef) (qualified chooseHero : Bool) : Option Bool := do
  let (s, target) ← placeCard (goAgain (game [card, hero qualified])) opponent .hero (hero qualified)
  let (s, weapon) ← placeCard s opponent .weapon blade
  let (s, ownWeapon) ← placeCard s payer .weapon blade
  let attacked ← cast s card
  let damaged ← resolveSingleTrigger attacked
  let done ← if qualified then do
      let choosing ← resolveSingleTrigger damaged
      runActions choosing [act (.pickMode (if chooseHero then 0 else 1))]
    else if damaged.pendingTriggers.isEmpty then some damaged else none
  let hit ← fight done
  return (hit.obj? target).any (·.tapped) == (qualified && chooseHero) &&
    (hit.obj? weapon).any (·.tapped) == (qualified && !chooseHero) &&
    (hit.obj? ownWeapon).any (!·.tapped) && hit.pendingTriggers.isEmpty

#guard [OMN.OMN_074_R, OMN.OMN_075_Y, OMN.OMN_076_B].all fun card =>
  [false, true].all fun lightningHero => [false, true].all fun chooseHero =>
    stunning card lightningHero chooseHero == some true

private def starfall (card : CardDef) (shield : Nat) (token : Option CardDef)
    (untaps earlierInstant duringStack : Bool) : Option Bool := do
  let (initial, weapon) ← placeCard (game [card]) payer .weapon staff
  let initial := tapObject initial weapon
  let ready ← if earlierInstant then cast initial instant else some initial
  let (ready, id) ← placeInHand ready payer card
  let declared ← runActions ready [act (.playCard id), act (.pickHeroTarget opponent)]
  let prepared ← if duringStack then cast declared instant else some declared
  let finished ← runActions prepared passBoth
  let expected := if earlierInstant || duringStack then 39 else 40
  let shieldRegistered := (activeDamageReplacements finished payer .physical).any fun replacement =>
    replacement.action == .shieldPrevent shield
  return finished.lifeOf opponent == expected && (shield == 0 || shieldRegistered) &&
    token.all (fun minted => countTokens finished minted == 1) &&
    (finished.obj? weapon).any (!·.tapped) == untaps

#guard [
  (OMN.OMN_127_R, 4, none, false), (OMN.OMN_128_Y, 3, none, false), (OMN.OMN_129_B, 2, none, false),
  (OMN.OMN_130_Y, 0, some ponder, false), (OMN.OMN_131_Y, 0, some flow, false),
  (OMN.OMN_132_Y, 0, none, true)
].all fun (card, shield, token, untaps) => starfall card shield token untaps false false == some true &&
  starfall card shield token untaps true false == some true && starfall card shield token untaps false true == some true

private def astralBridge (instantOnTop : Bool) : Option Bool := do
  let card := OMN.OMN_098_R
  let top := if instantOnTop then instant else filler
  let (s, _) ← placeCard (game [card]) payer .deck top
  let done ← cast s card [act (.pickHeroTarget opponent)]
  return (done.zone (.player payer .deck)).isEmpty &&
    (done.zone (.player payer .graveyard)).any (fun id => (done.cardDefOf? id).any (·.id == top.id)) &&
    done.lifeOf opponent == (if instantOnTop then 39 else 40)

#guard [false, true].all fun instantOnTop => astralBridge instantOnTop == some true

private def visionary (recover : Bool) : Option Bool := do
  let card := OMN.OMN_151_R
  let (s, spell) ← placeCard (game [card]) payer .graveyard instant
  let (s, ineligible) ← placeCard s payer .graveyard filler
  let entered ← cast s card
  let struck ← fight entered
  let choosing ← resolveSingleTrigger struck
  let choose (id : Option ObjId) := act (.pickShuffleCard id)
  let done ← runActions choosing ((if recover then [choose (some spell)] else []) ++ [choose none])
  return !(legalActions choosing |>.contains (choose (some ineligible))) &&
    (done.locate spell).isNone == recover &&
    (done.zone (.player payer .deck)).length == (if recover then 1 else 0)

#guard [false, true].all fun recover => visionary recover == some true

private def gearTurner (search : Bool) : Option Bool := do
  let card := OMN.OMN_235_R
  let cog : CardDef :=
    { id := ⟨"Fixture cog item"⟩
      front := { name := "Fixture cog item", types := [.action], subtypes := [.item, .cog] } }
  let (s, part) ← placeCard (game [card, cog]) payer .deck cog
  let (s, _) ← placeCard s payer .deck filler
  let entered ← cast s card
  let struck ← fight entered
  let offered ← resolveSingleTrigger struck
  let decided ← runActions offered [act (.pickMay search)]
  let done ← if search then
      runActions decided [act (.pickShuffleCard (some part)), act (.pickShuffleCard none)]
    else some decided
  return countTokens done cog == (if search then 1 else 0) &&
    (done.zone (.player payer .deck)).length == (if search then 1 else 2)

#guard [false, true].all fun search => gearTurner search == some true

end FabTest.QuickstrikeStarfallSimulations
