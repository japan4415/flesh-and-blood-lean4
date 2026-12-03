module

import FabCards.OUT
import FabTest.CruSimulationFixtures
meta import FabCards.OUT
meta import FabTest.CruSimulationFixtures

namespace FabTest.MaskOfShiftingPerspectives

open Fab FabCards FabTest.CruSimulationFixtures

private def hero : CardDef := {
  id := ⟨"Mask of Shifting Perspectives fixture hero"⟩
  front := { name := "Fixture Hero", types := [.hero] } }

private def dagger : CardDef := {
  id := ⟨"Mask of Shifting Perspectives fixture dagger"⟩
  front := {
    name := "Fixture Dagger", types := [.weapon], subtypes := [.dagger, .oneHanded], power := some 2
    abilities := [WTR.weaponAttackAbility 0] } }

private def attack : CardDef := {
  id := ⟨"Mask of Shifting Perspectives fixture attack"⟩
  front := {
    name := "Fixture Attack", types := [.action], subtypes := [.attack], power := some 3
    cost := some { actionPoints := 1 } } }

private def filler : CardDef := {
  id := ⟨"Mask of Shifting Perspectives fixture filler"⟩
  front := { name := "Fixture Card", types := [.instant] } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[hero, dagger, attack, filler, OUT.OUT_139, OUT.OUT_140]⟩
    active := some payer, turn := 4, turnOrder := [payer, opponent], phase := .actionPhase
    pending := [.priority payer 0] }
  ((s.setLife payer 25).setLife opponent 25).setPool payer { actionPoints := 2 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def reactionWindow (s : GameState) (declared : ActionKind) : Option GameState := do
  let attack ← runActions s (act declared :: passBoth ++ passBoth)
  runActions attack (⟨.player opponent, .defendDone⟩ :: passBoth)

private def scenario (choose : Bool) : Option Bool := do
  let (s, _) ← placeCard board payer .hero hero
  let (s, victim) ← placeCard s opponent .hero hero
  let (s, mask) ← placeCard s payer .head OUT.OUT_140
  let (s, knives) ← placeCard s payer .arms OUT.OUT_139
  let (s, flicked) ← placeCard s payer .weapon dagger
  let (s, regular) ← placeCard s payer .weapon dagger
  let (s, hand) ← placeInHand s payer filler
  let (s, _) ← placeCard s payer .deck attack
  let (s, attacker) ← placeInHand s payer attack
  let reacting ← reactionWindow s (.playCard attacker)
  let installed ← runActions reacting (act (.activateAbility mask 0 none) :: passBoth)
  let hit ← runActions installed (act (.activateAbility knives 0 (some flicked) (some victim)) :: passBoth)
  let offered ← resolveSingleTrigger hit
  let selected ← if choose then runActions offered [act (.pickShuffleCard (some hand))] else some offered
  let settled ← runActions selected [act (.pickShuffleCard none)]
  let finished ← runActions settled (passBoth ++ passBoth)
  let closed := (closeCombatChainStep finished).1
  let ready := { closed with pending := [.priority payer 0] }
  let later ← reactionWindow ready (.attackWeapon regular)
  let laterHit ← runActions later passBoth
  let afterAnother ← resolveSingleTrigger laterHit
  return OUT.OUT_140.wfBool && !((legalActions s).contains (act (.activateAbility mask 0 none))) &&
    (installed.locate mask).isNone && hit.weaponHitsThisTurn.contains flicked &&
    afterAnother.delayedTriggers.length == 1 &&
    ((settled.zone (.player payer .hand)).any fun id => (settled.cardDefOf? id).any (·.id == attack.id)) == choose &&
    (legalActions offered).contains (act (.pickShuffleCard (some hand))) &&
    (legalActions afterAnother).contains (act (.pickShuffleCard none))

#guard scenario true == some true
#guard scenario false == some true

end FabTest.MaskOfShiftingPerspectives
