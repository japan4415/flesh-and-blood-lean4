module

import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.HuntedDaggerRewards

open Fab FabCards FabTest.CruSimulationFixtures

private def dagger (sword : Bool := false) : CardDef :=
  let name := if sword then "Reward fixture Sword" else "Reward fixture Dagger"
  { id := ⟨name⟩
    front := {
      name, types := [.weapon], subtypes := [if sword then .sword else .dagger, .oneHanded],
      power := some 2, abilities := [WTR.weaponAttackAbility 1] } }

private def board (hero : Option CardDef := none) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨hero.toList ++ [dagger false, dagger true, HNT.HNT_168, HNT.HNT_167]⟩,
    active := some payer, turn := 3, turnOrder := [payer, opponent],
    phase := .actionPhase, pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 3, resources := 1 }

private def hit (s : GameState) (weapon : ObjId) (flick : Bool) : Option GameState :=
  if flick then
    let attempt := Effect.prim (.flickDagger (.declared weapon) (.seated opponent) false)
    ((advance 64 { s with pending := .run payer weapon false [] [attempt] :: .flushTriggers :: s.pending } []).toOption).map Prod.fst
  else
    runActions s (⟨.player payer, .attackWeapon weapon⟩ ::
      (passBoth ++ passBoth ++ [⟨.player opponent, .defendDone⟩] ++ passBoth ++ passBoth))

private def fang (hero : CardDef) (marked flick : Bool) : Option Bool := do
  let (s, _) ← placeCard (board (some hero)) payer .hero hero
  let (s, blade) ← placeCard s payer .weapon (dagger false)
  let s := if marked then { s with markedPlayers := [opponent] } else s
  let result ← hit s blade flick
  let after ← if marked then resolveSingleTrigger result else some result
  return hero.wfBool && !isPlayerMarked after opponent &&
    controlledPermanentCount after payer HNT.HNT_167.id == (if marked then 1 else 0)

#guard [HNT.HNT_098, HNT.HNT_099].all fun hero =>
  [true, false].all fun marked => [true, false].all fun flick => fang hero marked flick == some true

private def discount (count : Nat) (sword : Bool) : Option Bool := do
  let (s, _) ← placeCard (board (some HNT.HNT_099)) payer .hero HNT.HNT_099
  let (s, blade) ← placeCard s payer .weapon (dagger sword)
  let s := createTokens s payer HNT.HNT_167.id count
  let s := s.setPool payer { actionPoints := 1, resources := 0 }
  let free := count ≥ 3 && !sword
  let payment := nextWeaponAttackResourceCost s payer blade 1
  let settled ← if free then runActions s (⟨.player payer, .attackWeapon blade⟩ :: passBoth) else some s
  return payment == (if free then 0 else 1) && settled.combat.isSome == free

#guard [2, 3].all fun count => [true, false].all fun sword => discount count sword == some true

private def vest (flick accept removeBefore : Bool) : Option Bool := do
  let vest := HNT.HNT_168
  let stain := CounterKind.named "stain"
  let (s, source) ← placeCard (board none) payer .chest vest
  let (s, blade) ← placeCard s payer .weapon (dagger false)
  let s := updateSingleObject s source (·.addCounterVal stain 2)
  let hitState ← hit s blade flick
  let s := if removeBefore then (destroyObject hitState source).1 else hitState
  let offered ← resolveSingleTrigger s
  let finished ← if removeBefore then some offered
    else runActions offered [⟨.player payer, .pickMay accept⟩]
  let base := if flick then 1 else 0
  let gained := accept && !removeBefore
  return vest.wfBool && (finished.locate source).isNone == (removeBefore || gained) &&
    (finished.poolOf payer).resources == base + (if gained then 1 else 0)

#guard [true, false].all fun flick => [true, false].all fun accept =>
  [true, false].all fun removeBefore => vest flick accept removeBefore == some true

end FabTest.HuntedDaggerRewards
