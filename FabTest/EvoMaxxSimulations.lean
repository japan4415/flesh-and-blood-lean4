module

import FabCards.EVO
import FabTest.CruSimulationFixtures
meta import FabCards.EVO
meta import FabTest.CruSimulationFixtures

namespace FabTest.EvoMaxxSimulations

open Fab FabTest.CruSimulationFixtures
open FabCards.EVO

private def physicalDriver := FabCards.ARC.ARC_036_R

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards ++ [EVO_234, physicalDriver, EVO_162_R]⟩, active := some payer,
    phase := .actionPhase, turn := 5, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 30).setLife opponent 30).setPool payer { actionPoints := 4, resources := 10 }

private def steamOf (s : GameState) (id : ObjId) : Nat :=
  ((s.obj? id).map (·.counterCount .steam)).getD 0

private def play (card : ObjId) : Action := ⟨.player payer, .playCard card⟩
private def answer (pay : Bool) : Action := ⟨.player payer, .pickMay pay⟩
private def chooseCrank (pay : Bool) : Action := ⟨.player payer, .pickMode (if pay then 1 else 0)⟩

private def maxxActivation (maxx : CardDef) (pay : Bool) : Option Bool := do
  let (s, hero) ← placeCard (board [maxx]) payer .hero maxx
  let activation : Action := ⟨.player payer, .activateAbility hero 0⟩
  let boosted := { s with boostsThisTurn := [payer] }
  let offered ← runActions boosted (activation :: passBoth)
  let (entered, events) ← (step 64 offered (chooseCrank pay)).toOption
  let [driver] := entered.zone (.player payer .permanent) | none
  return !(legalActions s).contains activation && offered.zone (.player payer .permanent) == [] &&
    !(legalActions entered).contains activation && (entered.cardDefOf? driver).any (·.id == EVO_234.id) &&
    steamOf entered driver == (if pay then 1 else 2) &&
    (entered.characteristics driver).any (·.keywords.contains .crank) &&
    events.contains (.cranked payer driver) == pay && entered.crankedThisTurn.contains payer == pay &&
    (entered.poolOf payer).resources == 8 &&
    (entered.poolOf payer).actionPoints == (if pay then 4 else 3)

#guard [EVO_004, EVO_005].all fun maxx => [false, true].all fun pay => maxxActivation maxx pay == some true

private def physical (fromStack pay : Bool) : Option Bool := do
  let (s, _) ← placeCard (board [EVO_005]) payer .hero EVO_005
  let (s, driver) ← placeInHand s payer physicalDriver
  let offered ← if fromStack then runActions s (play driver :: passBoth) else
    let body := Effect.prim (.putHandPermanent .controller { nameIn := ["Hyper Driver"] })
    let pending := [.run payer ⟨999⟩ false [] [body], .priority payer 0]
    let choosing ← ((advance 64 { s with pending } []).toOption).map Prod.fst
    runActions choosing [⟨.player payer, .pickShuffleCard (some driver)⟩, ⟨.player payer, .pickShuffleCard none⟩]
  let (entered, events) ← (step 64 offered (if fromStack then answer pay else chooseCrank pay)).toOption
  let [installed] := entered.zone (.player payer .permanent) | none
  return steamOf entered installed == (if pay then 2 else 3) &&
    events.contains (.cranked payer installed) == pay && entered.crankedThisTurn.contains payer == pay

#guard [false, true].all fun fromStack =>
  [false, true].all fun pay => physical fromStack pay == some true

private def tokenOutsideAction : Option Bool := do
  let (s, _) ← placeCard (board [EVO_005]) payer .hero EVO_005
  let body := Effect.prim (.createToken .controller EVO_234.id 1 [(.steam, 1)])
  let pending := [.run payer ⟨999⟩ false [] [body], .flushTriggers, .priority opponent 0]
  let (offered, _) ← (advance 64 { s with pending, active := some opponent } []).toOption
  let (emptied, events) ← (step 64 offered (chooseCrank true)).toOption
  let [driver] := emptied.zone (.player payer .permanent) | none
  let settled ← resolveSingleTrigger emptied
  return events.contains (.cranked payer driver) && emptied.crankedThisTurn.contains payer &&
    (settled.poolOf payer).actionPoints == (s.poolOf payer).actionPoints &&
    (settled.locate driver).isNone

#guard tokenOutsideAction == some true

private def spentByBoost : Option Bool := do
  let s := createTokens (board []) payer EVO_234.id 1 0 .permanent [(.steam, 1)]
  let [driver] := s.zone (.player payer .permanent) | none
  let (s, id) ← placeInHand s payer EVO_162_R
  let (s, _) ← placeCard s payer .deck EVO_162_R
  let paid ← runActions s [play id, answer true]
  let reloaded ← resolveSingleTrigger paid
  let removed ← resolveSingleTrigger reloaded
  return paid.boostsThisTurn.contains payer && steamOf reloaded driver == 0 &&
    (reloaded.poolOf payer).resources == (paid.poolOf payer).resources + 1 &&
    (removed.locate driver).isNone

#guard spentByBoost == some true

private def banksy (pay : Bool) : Option Bool := do
  let (s, weapon) ← placeCard (board [EVO_006, EVO_070_B]) payer .weapon EVO_006
  let (s, gears) ← placeInHand s payer EVO_070_B
  let offered ← runActions s (play gears :: passBoth)
  let accepted ← runActions offered [answer pay]
  let fire : Action := ⟨.player payer, .attackWeapon weapon⟩
  let [item] := accepted.zone (.player payer .permanent) | none
  if !pay then return !(legalActions s).contains fire && !(legalActions accepted).contains fire
  let attack ← runActions accepted (fire :: passBoth ++ passBoth)
  let hit ← runActions attack (⟨.player opponent, .defendDone⟩ :: passBoth ++ passBoth)
  let reward ← resolveSingleTrigger hit
  let replenished ← if steamOf reward item == 1 then some reward else do
    let .chooseModal player _ _ _ options _ :: _ := reward.pending | none
    let mode ← options.idxOf? (.prim (.addCounter (.declared item) .steam (.const 1)))
    runActions reward [⟨.player player, .pickMode mode⟩]
  let (reset, _) ← microStep { replenished with pending := [.endTurnCleanup payer] }
  return hit.lifeOf opponent == 27 && steamOf accepted item == 0 &&
    steamOf replenished item == 1 && reset.crankedThisTurn.isEmpty

#guard [false, true].all fun pay => banksy pay == some true

end FabTest.EvoMaxxSimulations
