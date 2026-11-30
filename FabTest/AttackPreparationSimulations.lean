module

import FabCards.ELE
import FabCards.SEA
import FabCards.MST
import FabCards.MPW
import FabCards.SUP
import FabTest.CruSimulationFixtures
meta import FabCards.ELE
meta import FabCards.SEA
meta import FabCards.MST
meta import FabCards.MPW
meta import FabCards.SUP
meta import FabTest.CruSimulationFixtures

namespace FabTest.AttackPreparationSimulations

open Fab FabTest.CruSimulationFixtures

private def ordinary := FabCards.WTR.WTR_203_R

private def bow : CardDef :=
  { id := ⟨"attack-preparation-test-bow"⟩
    front := { name := "Fixture bow", types := [.weapon], subtypes := [.bow, .twoHanded] } }

private def arrow : CardDef :=
  { ordinary with
    id := ⟨"attack-preparation-test-arrow"⟩
    front := { ordinary.front with
      subtypes := [.attack, .arrow]
      cost := some { actionPoints := 1 }
      power := some 2 } }

private def sword : CardDef :=
  { id := ⟨"attack-preparation-test-sword"⟩
    front := { name := "Fixture sword", types := [.weapon], subtypes := [.sword, .oneHanded],
               power := some 2, abilities := [FabCards.WTR.weaponAttackAbility 1] } }

private def board (cards : List CardDef) : GameState :=
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨[ordinary, bow, arrow, sword] ++ cards⟩, active := some payer,
      turn := 7, phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((initial.setLife payer 30).setLife opponent 38).setPool payer { actionPoints := 5, resources := 18 }

private def play (id : ObjId) : Action := ⟨.player payer, .playCard id⟩

private def attack (s : GameState) (source : Action) : Option (GameState × ChainLink) := do
  let defended ← runActions s (source :: (passBoth ++ passBoth))
  let link ← defended.combat.bind CombatChain.activeLink?
  return (defended, link)

private def completeLink (s : GameState) : Option GameState :=
  runActions s (⟨.player opponent, .defendDone⟩ :: (passBoth ++ passBoth ++ passBoth))

private def arsenal (base : CardDef) (bonus : Nat) (faceUp : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [base]) payer .weapon bow
  let (s, source) ← placeInHand s payer base
  let (s, arrowId) ← placeInHand s payer arrow
  let (s, otherId) ← placeInHand s payer ordinary
  let preparing ← runActions s (play source :: passBoth)
  let select (id : Option ObjId) : Action := ⟨.player payer, .pickShuffleCard id⟩
  let settled ← if faceUp then runActions preparing [select (some arrowId), select none]
    else runActions preparing [⟨.player payer, .arsenalPut arrowId⟩]
  let declined ← runActions preparing (if faceUp then [select none] else [⟨.player payer, .arsenalSkip⟩])
  let zone := Zone.player payer .arsenal
  let current ← (settled.zone zone).head?
  let (attacking, link) ← attack settled (play current)
  return (settled.obj? current).any (·.faceDown == !faceUp) &&
    (settled.zone (.player payer .hand)).contains otherId && (declined.zone zone).isEmpty &&
    (!faceUp || !(step 64 preparing (select (some otherId))).isOk) &&
    link.playedFromArsenal && linkAttackPower attacking link == 2 + bonus &&
    (settled.poolOf payer).actionPoints == 5

#guard [(FabCards.ELE.ELE_219_R, 4), (FabCards.ELE.ELE_220_Y, 3), (FabCards.ELE.ELE_221_B, 2)].all
  fun (card, bonus) => arsenal card bonus false == some true

#guard [(FabCards.SEA.SEA_120_R, 3), (FabCards.SEA.SEA_121_Y, 2), (FabCards.SEA.SEA_122_B, 1)].all
  fun (card, bonus) => arsenal card bonus true == some true

private def raisedBlades : Option Bool := do
  let base := FabCards.MPW.MPW_032_R
  let (s, weapon) ← placeCard (board [base]) payer .weapon sword
  let (s, _) ← placeCard s payer .deck ordinary
  let (s, kept) ← placeInHand s payer arrow
  let (s, id) ← placeInHand s payer base
  let selecting ← runActions s (play id :: passBoth)
  let resolved ← runActions selecting [⟨.player payer, .handToDeckPick kept⟩]
  let top ← (resolved.zone (.player payer .deck)).head?
  let (next, link) ← attack resolved ⟨.player payer, .attackWeapon weapon⟩
  return (resolved.cardDefOf? top).any (·.id == arrow.id) &&
    (resolved.zone (.player payer .hand)).length == 1 &&
    next.lifeOf opponent == 38 && linkAttackPower next link == 5

#guard raisedBlades == some true

private def crowd (base token : CardDef) (pitch : CardDef) (create : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [base, token, pitch]) payer .pitch pitch
  let (s, source) ← placeInHand s payer base
  let (s, fighter) ← placeInHand s payer ordinary
  let ready ← runActions s (play source :: passBoth)
  let (next, link) ← attack ready (play fighter)
  return controlledPermanentCount ready payer token.id == (if create then 1 else 0) &&
    (ready.poolOf payer).actionPoints == 5 &&
    linkAttackPower next link == (ordinary.front.power.getD 0).toNat + 3

#guard crowd FabCards.SUP.SUP_119_R FabCards.TCC.TCC_105 ordinary true == some true
#guard crowd FabCards.SUP.SUP_138_R FabCards.TCC.TCC_107 FabCards.WTR.WTR_189_Y true == some true
#guard crowd FabCards.SUP.SUP_138_R FabCards.TCC.TCC_107 FabCards.WTR.WTR_190_B false == some true

private def colored (name : String) (color : Option ColorStrip) : CardDef :=
  { ordinary with
    id := ⟨name⟩
    front := { ordinary.front with
      color
      power := some 2
      cost := some { actionPoints := 1 } } }

private def leyline : Option Bool := do
  let spell := FabCards.MST.MST_193_Y
  let cards := [colored "prismatic-blue" (some .blue), colored "prismatic-red" (some .red),
    colored "prismatic-blue-again" (some .blue), colored "prismatic-colorless" none,
    colored "prismatic-yellow" (some .yellow)]
  let (s, source) ← placeInHand (board (spell :: cards)) payer spell
  let ready ← runActions s (play source :: passBoth)
  let (_, powers) ← cards.foldlM (fun (current, powers) card => do
    let (next, id) ← placeInHand current payer card
    let (attacking, link) ← attack next (play id)
    let completed ← completeLink attacking
    return (completed, powers ++ [linkAttackPower attacking link])) (ready, [])
  return powers == [5, 3, 2, 2, 4]

#guard leyline == some true

end FabTest.AttackPreparationSimulations
