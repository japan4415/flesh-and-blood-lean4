module

import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.GlyphOverlay

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef :=
  { id := ⟨"Glyph Overlay test hero"⟩
    front := { name := "Glyph Overlay test hero", types := [.hero], life := some 40, intellect := some 4 } }

private def plain : CardDef :=
  { id := ⟨"Overlay test aura"⟩
    front := { name := "Overlay test aura", types := [.action], subtypes := [.aura] } }

private def opposingSigil : CardDef :=
  { plain with id := ⟨"Opposing test sigil"⟩, front := { plain.front with name := "Opposing test Sigil" } }

private def sigilToken : CardDef :=
  { id := ⟨"Overlay sigil token"⟩
    front := { name := "Overlay Sigil token", types := [.token], subtypes := [.aura] } }

private def board (card : CardDef) : Option (GameState × ObjId × ObjId) := do
  let s : GameState := {
    config := .ccDuel, turnOrder := [payer, opponent], active := some payer, turn := 4
    phase := .actionPhase, pending := [.priority payer 0]
    cards := ⟨[hero, plain, opposingSigil, sigilToken, card, ROS.ROS_045_B, ROS.ROS_088_B, ELE.ELE_109, ELE.ELE_110]⟩ }
  let s := ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 10, actionPoints := 3 }
  let (s, _) ← placeCard s payer .hero hero
  let (s, theirHero) ← placeCard s opponent .hero hero
  let (s, _) ← placeCard s payer .deck plain
  let (s, _) ← placeCard s opponent .deck plain
  let (s, fromHand) ← placeCard s payer .hand card
  return (s, theirHero, fromHand)

private def stack (s : GameState) (fromHand : ObjId) : Option (GameState × ObjId) := do
  let stacked ← runActions s [⟨.player payer, .playCard fromHand⟩, ⟨.player payer, .pickHeroTarget opponent⟩]
  let [layer] := stacked.zone .stack | none
  return (stacked, layer)

private def completeShuffle (s : GameState) : Option (GameState × PlayerId) := do
  let some (.chanceShuffle (.player player .deck)) := s.pending.head? | none
  let done ← runActions s [⟨.chance, .shuffleOrder (s.zone (.player player .deck)).reverse⟩]
  return (done, player)

private def withSigils (card : CardDef) (damage : Nat) (prevent : Bool) : Option Bool := do
  let (s, theirHero, fromHand) ← board card
  let (s, plainId) ← placeCard s payer .permanent plain
  let (s, own) ← placeCard s payer .permanent ROS.ROS_045_B
  let (s, borrowed) ← placeCard s opponent .permanent ROS.ROS_088_B
  let (s, theirs) ← placeCard s opponent .permanent opposingSigil
  let s := updateSingleObject s borrowed fun object => { object with controller := payer }
  let (s, layer) ← stack s fromHand
  let s := createTokens s payer sigilToken.id 1
  let token ← (s.zone (.player payer .permanent)).head?
  let ready := if prevent then
    (execPrim s opponent theirHero [] (.preventNextDamage (.seated opponent) (.const 3) .thisTurn (some .arcane))).1
    else s
  let passed ← runActions ready [⟨.player payer, .pass⟩]
  let (resolved, events) ← (step 64 passed ⟨.player opponent, .pass⟩).toOption
  let moved := events.filterMap fun
    | .moved old id _ (.player player .deck) => some (old, id, player)
    | _ => none
  if prevent then
    return card.wfBool && resolved.lifeOf payer == 40 && resolved.arcaneDamageFrom layer == damage &&
      moved.isEmpty && [own, borrowed, theirs, plainId, token].all fun id => (resolved.locate id).isSome
  else
    let (next, first) ← completeShuffle resolved
    let (done, second) ← completeShuffle next
    let stillInArena := [theirs, plainId].all fun id => (done.locate id).any Zone.isArena
    let found physicalId player := (done.zone (.player player .deck)).any fun id =>
      (done.obj? id).any (fun obj => obj.kind.phys? == some ⟨physicalId.n⟩)
    return card.wfBool && done.lifeOf payer == 41 && done.arcaneDamageFrom layer == damage + 3 &&
      first != second && moved.length == 3 && resolved.pendingTriggers.length + done.pendingTriggers.length >= 2 &&
      moved.any (fun (old, id, player) => old == token && player == payer && (done.obj? id).isNone) &&
      found own payer && found borrowed opponent && stillInArena

#guard [(ROS.ROS_173_R, 3), (ROS.ROS_174_Y, 2), (ROS.ROS_175_B, 1)].all fun (card, damage) =>
  [true, false].all fun prevent => withSigils card damage prevent == some true

private def amplifiedWithoutSigils : Option Bool := do
  let (s, _, fromHand) ← board ROS.ROS_175_B
  let (s, layer) ← stack s fromHand
  let s := (execPrim s payer layer [] (.amp .controller 1)).1
  let done ← runActions s passBoth
  return done.lifeOf payer == 41 && done.arcaneDamageFrom layer == 2 &&
    (done.pending.head? == some (.priority payer 0))

#guard amplifiedWithoutSigils == some true

end FabTest.GlyphOverlay
