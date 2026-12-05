module

import FabCards.PEN
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.PEN
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.DefendHeroEffects

open Fab FabCards FabTest.CruSimulationFixtures

private def strike := WTR.WTR_203_R

private def hero (talent : Talent) : CardDef :=
  { id := ⟨"defend-hero-fixture-hero"⟩
    front := { name := "Fixture hero", types := [.hero], supertypes := [.talent talent] } }

private def spare := WTR.WTR_206_R

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[strike, spare] ++ cards⟩, active := some payer, turn := 4,
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  ((initial.setLife payer 40).setLife opponent 40).setPool payer { actionPoints := 1, resources := 3 }

private def defendWith (s : GameState) (block : ObjId) : Option GameState := do
  let (s, attack) ← placeInHand s payer strike
  runActions s (⟨.player payer, .playCard attack⟩ :: passBoth ++ passBoth ++
    [⟨.player opponent, .defendCard block⟩, ⟨.player opponent, .defendDone⟩])

private def crown : Option Bool := do
  let gear := PEN.PEN_227
  let attacker := hero .reviled
  let (s, playerHero) ← placeCard (board [gear, attacker]) payer .hero attacker
  let (s, opposingHero) ← placeCard s opponent .hero attacker
  let (s, attackerGear) ← placeCard s payer .head gear
  let (s, crown) ← placeCard s opponent .head gear
  let triggered ← defendWith s crown
  let frozen ← resolveSingleTrigger triggered
  let otherTurn := { frozen with active := some opponent }.startTurnEffects
  let ownerTurn := { otherTurn with active := some payer }.startTurnEffects
  return gear.wfBool && frozen.isFrozen playerHero && !frozen.isFrozen opposingHero &&
    !frozen.isFrozen attackerGear && otherTurn.isFrozen playerHero && !ownerTurn.isFrozen playerHero

#guard crown == some true

private def twoFaced (discardNew : Bool) : Option Bool := do
  let gear := PEN.PEN_299
  let (s, head) ← placeCard (board [gear]) opponent .head gear
  let (s, old) ← placeInHand s payer strike
  let (s, _) ← placeCard s payer .deck spare
  let triggered ← defendWith s head
  let picking ← resolveSingleTrigger triggered
  let new ← (picking.zone (.player payer .hand)).find? fun id =>
    (picking.cardDefOf? id).any (·.id == spare.id)
  let pick (id : Option ObjId) : Action := ⟨.player opponent, .pickShuffleCard id⟩
  let selected := if discardNew then new else old
  let settled ← runActions picking [pick (some selected), pick none]
  return gear.wfBool && (legalActions picking).contains (pick (some new)) &&
    picking.drewCardThisTurn.contains payer &&
    ((settled.zone (.player payer .graveyard)).head?.bind settled.cardDefOf?).any
      (·.id == (if discardNew then spare.id else strike.id)) &&
    (settled.zone (.player payer .hand)).length == 1

#guard [true, false].all fun discardNew => twoFaced discardNew == some true

private def crowd (trap token reward : CardDef) (talent : Talent) (qualifies hasToken : Bool) : Option Bool := do
  let attacker := hero (if qualifies then talent else .light)
  let (s, _) ← placeCard (board [trap, token, reward, attacker]) payer .hero attacker
  let (s, blocker) ← placeInHand s opponent trap
  let s := createTokens s opponent token.id 1
  let s := if hasToken then createTokens s payer token.id 1 else s
  let defended ← defendWith s blocker
  let resolved ← if qualifies then resolveSingleTrigger defended else some defended
  return trap.wfBool && defended.pendingTriggers.length == (if qualifies then 1 else 0) &&
    controlledPermanentCount resolved opponent token.id == 1 &&
    controlledPermanentCount resolved payer token.id == (if hasToken && !qualifies then 1 else 0) &&
    controlledPermanentCount resolved opponent reward.id == (if qualifies && hasToken then 1 else 0)

#guard [true, false].all fun qualifies => [true, false].all fun hasToken =>
  crowd SUP.SUP_062_B TCC.TCC_105 SUP.SUP_241 .reviled qualifies hasToken == some true &&
  crowd SUP.SUP_124_B SUP.SUP_241 TCC.TCC_105 .revered qualifies hasToken == some true

end FabTest.DefendHeroEffects
