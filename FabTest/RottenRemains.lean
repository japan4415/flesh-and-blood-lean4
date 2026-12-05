module

import FabCards.CRU
import FabCards.HNT
import FabTest.CruSimulationFixtures
meta import FabCards.CRU
meta import FabCards.HNT
meta import FabTest.CruSimulationFixtures

namespace FabTest.RottenRemains

open Fab FabCards FabTest.CruSimulationFixtures

private def remains := HNT.HNT_221_B
private def snag := CRU.CRU_182_B

private def graveyardCard (power : Int) : CardDef := {
  id := ⟨"Rotten Remains fixture " ++ toString power⟩
  front := { name := "Fixture Card", types := [.action], subtypes := [.attack], power := some power } }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩
private def choose (card : ObjId) : Action := act (.pickShuffleCard (some card))
private def confirm : Action := act (.pickShuffleCard none)

private def scenario (rounds : Nat) (missing prevented : Bool) : Option Bool := do
  let eligible := graveyardCard 1
  let unrelated := graveyardCard 2
  let s : GameState := {
    config := .ccDuel, cards := ⟨[remains, snag, eligible, unrelated]⟩, active := some payer
    turn := 3, phase := .actionPhase, pending := [.priority payer 0], turnOrder := [payer, opponent] }
  let s := ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 1 }
  let (s, source) ← placeInHand s payer remains
  let (s, restrict) ← placeInHand s payer snag
  let (s, a) ← placeCard s payer .graveyard eligible
  let (s, b) ← placeCard s payer .graveyard eligible
  let (s, c) ← placeCard s opponent .graveyard (if missing then unrelated else eligible)
  let (s, d) ← placeCard s opponent .graveyard (if missing then unrelated else eligible)
  let (s, wrong) ← placeCard s payer .graveyard unrelated
  let s ← if prevented then runActions s (act (.playCard restrict) :: passBoth) else some s
  let collected ← runActions s (act (.playCard source) :: passBoth)
  let choosing ← resolveSingleTrigger collected
  let actions := legalActions choosing
  let first ← if missing || rounds == 0 then some choosing else runActions choosing [choose a]
  let complete ← if missing then some choosing
    else if rounds == 0 then runActions choosing [confirm]
    else do
      let once ← runActions first [choose c, confirm]
      if rounds == 1 then runActions once [confirm]
      else runActions once [choose b, choose d, confirm]
  let link ← complete.combat.bind CombatChain.activeLink?
  let eligibleOnly := !(actions.contains (choose wrong)) && !(actions.contains (choose a)) == missing
  return remains.wfBool && eligibleOnly &&
    ((missing || rounds == 0) ||
      (!(legalActions first).contains confirm && !(legalActions first).contains (choose b))) &&
    (complete.zone (.player payer .banished)).length == rounds &&
    (complete.zone (.player opponent .banished)).length == rounds &&
    linkAttackPower complete link == (if prevented then 1 else 1 + rounds)

#guard scenario 0 true false == some true
#guard scenario 0 false false == some true
#guard scenario 1 false false == some true
#guard scenario 2 false false == some true
#guard scenario 2 false true == some true

end FabTest.RottenRemains
