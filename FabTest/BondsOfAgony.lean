module

import FabCards.MST
import FabTest.CruSimulationFixtures
meta import FabCards.MST
meta import FabTest.CruSimulationFixtures

namespace FabTest.BondsOfAgony

open Fab FabCards FabTest.CruSimulationFixtures

private def react : CardDef := {
  id := ⟨"Bonds reaction fixture"⟩, front := {
    name := "Fixture Reaction", types := [.attackReaction], cost := some {}, playEffect := some { body := .nop } } }

private def copy (ident : String) : CardDef := {
  id := ⟨ident⟩, front := { name := "One Shared Name", types := [.action] } }

private def handCard : CardDef := copy "Bonds hand"
private def deckCard : CardDef := copy "Bonds deck"
private def graveCard : CardDef := copy "Bonds grave"
private def unrelated : CardDef := { id := ⟨"Bonds unrelated"⟩, front := { name := "Different Name" } }

private def board : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨[MST.MST_103_B, react, handCard, deckCard, graveCard, unrelated]⟩
    active := some payer, phase := .actionPhase, turn := 3, turnOrder := [payer, opponent]
    pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def pick (id : Option ObjId) : Action := act (.pickShuffleCard id)

private def attacking (count : Nat) : Option GameState := do
  let (s, attack) ← placeInHand board payer MST.MST_103_B
  let s ← (List.range count).foldlM (fun state _ => (placeInHand state payer react).map Prod.fst) s
  runActions s (act (.playCard attack) :: passBoth ++ passBoth)

private def declareReactions (s : GameState) : Option GameState := do
  let ready ← runActions s (⟨.player opponent, .defendDone⟩ :: passBoth)
  let reactions := ready.zone (.player payer .hand)
  reactions.foldlM (fun state id => runActions state (act (.playCard id) :: passBoth)) ready

private def tooFew : Option Bool := do
  let s ← attacking 2
  let ready ← declareReactions s
  let link ← ready.combat.bind CombatChain.activeLink?
  let hit ← runActions ready passBoth
  return link.attackReactionCount == 2 && linkAttackPower ready link == 1 && hit.pendingTriggers.isEmpty

private def nameSearch : Option Bool := do
  let s ← attacking 3
  let (s, looked) ← placeInHand s opponent handCard
  let (s, duplicate) ← placeInHand s opponent handCard
  let (s, top) ← placeCard s opponent .deck deckCard
  let (s, filler) ← placeCard s opponent .deck unrelated
  let (s, grave) ← placeCard s opponent .graveyard graveCard
  let ready ← declareReactions s
  let link ← ready.combat.bind CombatChain.activeLink?
  let hit ← runActions ready passBoth
  let looking ← resolveSingleTrigger hit
  let named ← runActions looking [pick (some looked), pick none]
  let .chooseShuffleCards chooser 3 choices [] false (some visible) :: _ := named.pending | none
  let banished ← runActions named ([duplicate, top, grave].map (pick ∘ some) ++ [pick none])
  let shuffled ← runActions banished [⟨.chance, .shuffleOrder [filler]⟩]
  return MST.MST_103_B.wfBool && link.attackReactionCount == 3 && linkAttackPower ready link == 4 &&
    chooser == payer && choices.contains looked && !(choices.contains filler) &&
    (visible.viewedCards.getD []).contains filler &&
    banished.pending.head? == some (.chanceShuffle (.player opponent .deck)) &&
    (shuffled.zone (.player opponent .banished)).length == 3 && (shuffled.zone (.player opponent .hand)).contains looked

#guard tooFew == some true
#guard nameSearch == some true

end FabTest.BondsOfAgony
