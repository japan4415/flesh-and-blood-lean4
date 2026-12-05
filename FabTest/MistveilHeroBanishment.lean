module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.MistveilHeroBanishment

open Fab FabCards FabTest.CruSimulationFixtures

private def attack (name : String) (color : ColorStrip) (stealth : Bool := false) : CardDef :=
  { id := ⟨name⟩
    front := {
      name, types := [.action], subtypes := [.attack], color := some color, power := some 3,
      cost := some { resources := 4, actionPoints := 1 }, defense := some 3
      keywords := if stealth then [.stealth, .goAgain] else [.goAgain] } }

private def blue := attack "Fixture blue attack" .blue
private def red := attack "Fixture red attack" .red
private def stealth := attack "Fixture stealth attack" .red true
private def previousBlock := attack "Fixture previous defender" .yellow

private def armor : CardDef :=
  { id := ⟨"Fixture armor"⟩
    front := { name := "Fixture armor", types := [.equipment], subtypes := [.head], defense := some 1 } }

private def xInstant : CardDef :=
  { id := ⟨"Fixture X instant"⟩
    front := { name := "Fixture X instant", types := [.instant], color := some .blue, cost := some {}, xCostFactor := 1 } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def defend (kind : ActionKind) : Action := ⟨.player opponent, kind⟩

private def board (extras : List CardDef) (resources : Nat := 16) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨extras ++ [blue, red, stealth, previousBlock, armor, xInstant]⟩
    active := some payer, turn := 4, phase := .actionPhase, turnOrder := [payer, opponent],
    pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources, chi := 3, actionPoints := 5 }

private def activate (s : GameState) (hero : ObjId) (top : Option ObjId := none) : Option GameState := do
  let waiting ← runActions s (act (.activateAbility hero 1) :: passBoth)
  if (s.zone (.player opponent .deck)).isEmpty then some waiting
  else if top.isSome then runActions waiting [act (.pickShuffleCard top), act (.pickShuffleCard none)]
  else runActions waiting [act (.pickShuffleCard none)]

private def borrowing (hero : CardDef) (take : Bool) : Option Bool := do
  let (s, heroId) ← placeCard (board [hero] 2) payer .hero hero
  let (s, oldBlue) ← placeCard s opponent .banished blue
  let (s, oldRed) ← placeCard s opponent .banished red
  let (s, ownBlue) ← placeCard s payer .banished blue
  let (s, top) ← placeCard s opponent .deck blue
  let ready ← activate s heroId (if take then some top else none)
  let (ready, newBlue) ← placeCard ready opponent .banished blue
  let tax : ContinuousEffect := {
    id := ready.nextTimestamp, source := heroId, controller := payer, target := .cardPlaysBy payer .any false
    op := .addCostRes 1, duration := .thisTurn, timestamp := ⟨ready.nextTimestamp⟩ }
  let taxed := { ready with activeEffects := tax :: ready.activeEffects }
  let paid ← runActions taxed [act (.playCard oldBlue)]
  let concealed := updateSingleObject ready newBlue Object.conceal
  return hero.front.wfBool && (ready.poolOf payer).chi == 0 &&
    (ready.zone (.player opponent .deck)).isEmpty == take &&
    canPlayFromBanished ready payer oldBlue && canPlayFromBanished ready payer newBlue &&
    !canPlayFromBanished ready payer oldRed && !canPlayFromBanished ready payer ownBlue &&
    !canPlayFromBanished concealed payer newBlue && !canPlayFromBanished ready.finishTurnEffects payer newBlue &&
    (paid.poolOf payer).resources == 1 && (paid.poolOf payer).actionPoints == 4

#guard [MST.MST_001, MST.MST_002].all fun hero => [true, false].all fun take => borrowing hero take == some true

private def chooseX (allowRegular : Bool) : Option Bool := do
  let hero := MST.MST_002
  let (s, heroId) ← placeCard (board [hero]) payer .hero hero
  let (s, x) ← placeCard s opponent .banished xInstant
  let ready ← activate s heroId
  let regular : ContinuousEffect := {
    id := ready.nextTimestamp, source := heroId, controller := payer, target := .obj x,
    op := .allowBanishedPlay none, duration := .thisTurn, timestamp := ⟨ready.nextTimestamp⟩ }
  let ready := if allowRegular then { ready with activeEffects := regular :: ready.activeEffects } else ready
  let waiting ← runActions ready [act (.playCard x)]
  let declared ← if allowRegular then runActions waiting [act (.pickMay true)] else some waiting
  let blocked : ContinuousEffect := {
    id := ready.nextTimestamp + 1, source := heroId, controller := payer, target := .player payer,
    op := .cantPitchOrPlayBaseCost 0, duration := .thisTurn, timestamp := ⟨ready.nextTimestamp + 1⟩ }
  let restricted := { ready with activeEffects := blocked :: ready.activeEffects }
  return (legalActions declared).contains (act (.pickVariableResources (some 0))) &&
    !(legalActions declared).contains (act (.pickVariableResources (some 1))) &&
    !(legalActions restricted).contains (act (.playCard x))

#guard [false, true].all fun regular => chooseX regular == some true

private def beginAttack (s : GameState) (card : CardDef) : Option GameState := do
  let (s, id) ← placeInHand s payer card
  runActions s (act (.playCard id) :: (passBoth ++ passBoth))

private def resolveLink (s : GameState) (defenders : List ObjId) : Option GameState :=
  runActions s ((defenders.map (fun id => defend (.defendCard id))) ++
    [defend .defendDone] ++ passBoth ++ passBoth ++ passBoth)

private def stealthBanish (withStealth : Bool) : Option Bool := do
  let hero := MST.MST_001
  let (s, _) ← placeCard (board [hero]) payer .hero hero
  let (s, old) ← placeInHand s opponent previousBlock
  let (s, current) ← placeInHand s opponent blue
  let (s, armorId) ← placeCard s opponent .head armor
  let first ← beginAttack s red
  let previous ← resolveLink first [old]
  let second ← beginAttack previous (if withStealth then stealth else red)
  let resolved ← resolveLink second [current, armorId]
  let after ← if withStealth then resolveSingleTrigger resolved else some resolved
  let blueAway := (after.zone (.player opponent .banished)).any fun id =>
    (after.cardDefOf? id).any (·.id == blue.id)
  return blueAway == withStealth && (after.zone .combatChain).any (fun id =>
    (after.cardDefOf? id).any (·.id == previousBlock.id)) &&
    (after.zone .combatChain).any (fun id => (after.cardDefOf? id).any (·.id == armor.id))

#guard [true, false].all fun hasStealth => stealthBanish hasStealth == some true

private def equipment (gear token : CardDef) (slot : ZoneKind) : Option Bool := do
  let (s, gearId) ← placeCard (board [gear, token]) payer slot gear
  let defending ← beginAttack s red
  let reacting ← runActions defending ([defend .defendDone] ++ passBoth)
  let ready ← runActions reacting (act (.activateAbility gearId 0) :: passBoth)
  return gear.front.wfBool && (s.locate gearId).isSome && (ready.locate gearId).isNone &&
    (ready.poolOf payer).resources + 1 == (reacting.poolOf payer).resources &&
    (ready.zone (.player payer .hand)).any (fun id => (ready.cardDefOf? id).any (·.id == token.id))

#guard equipment MST.MST_006 MST.MST_024 .arms == some true
#guard equipment MST.MST_007 MST.MST_023 .legs == some true

end FabTest.MistveilHeroBanishment
