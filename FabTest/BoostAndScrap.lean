module

import FabCards.OMN
import FabCards.PEN
import FabTest.CruSimulationFixtures
meta import FabCards.OMN
meta import FabCards.PEN
meta import FabTest.CruSimulationFixtures

namespace FabTest.BoostAndScrap

open Fab FabCards FabTest.CruSimulationFixtures

private def driver : CardDef :=
  { id := ⟨"Boost and Scrap Hyper Driver"⟩
    front := { name := "Hyper Driver", types := [.action], subtypes := [.item] } }

private def cog : CardDef :=
  { id := ⟨"Boost and Scrap Cog"⟩
    front := { name := "Boost and Scrap Cog", types := [.action], subtypes := [.item, .cog] } }

private def helmet : CardDef :=
  { id := ⟨"Boost and Scrap Evo helmet"⟩
    front := { name := "Boost and Scrap Evo helmet", types := [.equipment], subtypes := [.head, .evo] } }

private def bracers : CardDef :=
  { id := ⟨"Boost and Scrap Evo bracers"⟩
    front := { name := "Boost and Scrap Evo bracers", types := [.equipment], subtypes := [.arms, .evo] } }

private def board (cards : List CardDef) : GameState :=
  let s : GameState := {
    config := .ccDuel, cards := ⟨cards⟩, active := some payer, turn := 4
    phase := .actionPhase, turnOrder := [payer, opponent], pending := [.priority payer 0] }
  ((s.setLife payer 40).setLife opponent 40).setPool payer { resources := 4, actionPoints := 3 }

private def act (kind : ActionKind) : Action := ⟨.player payer, kind⟩

private def ghost : Option Bool := do
  let card := PEN.PEN_063_B
  let (s, plain) ← placeCard (board [card, helmet, bracers]) payer .banished card
  let (s, _) ← placeCard s payer .head helmet
  let (s, _) ← placeCard s payer .deck card
  let (boosted, again, _) := applyBoost s payer false
  let [(banished, _)] := boosted.boostBanishedThisTurn | none
  let attacked ← runActions boosted (act (.playCard banished) :: passBoth)
  let link ← attacked.combat.bind CombatChain.activeLink?
  let (upgraded, _) ← placeCard attacked payer .arms bracers
  return card.wfBool && again && banished != plain &&
    (legalActions boosted).contains (act (.playCard banished)) &&
    !(legalActions boosted).contains (act (.playCard plain)) &&
    !canPlayFromBanished { boosted with boostBanishedThisTurn := [] } payer banished &&
    linkAttackPower attacked link == 2 && linkAttackPower upgraded link == 3

#guard ghost == some true

private def scrapAndAttack (s : GameState) (source material : ObjId) (pay : Bool) : Option GameState := do
  let prompt ← runActions s [act (.playCard source)]
  let pick := if pay then [act (.pickShuffleCard (some material))] else []
  runActions prompt (pick ++ [act (.pickShuffleCard none)] ++ passBoth)

private def driverReward (scrapDriver pay : Bool) : Option Bool := do
  let card := PEN.PEN_065_R
  let token := EVO.EVO_234
  let (s, source) ← placeInHand (board [card, token, driver, cog]) payer card
  let (s, material) ← placeCard s payer .graveyard (if scrapDriver then driver else cog)
  let attacked ← scrapAndAttack s source material pay
  let link ← attacked.combat.bind CombatChain.activeLink?
  let resolved ← resolveSingleTrigger attacked
  let tokens := (resolved.zone (.player payer .permanent)).filter fun id =>
    (resolved.cardDefOf? id).any (·.id == token.id)
  let reward := scrapDriver && pay
  return card.wfBool && attacked.pendingTriggers.length == 1 && linkAttackPower attacked link == 3 &&
    linkAttackPower resolved link == (if reward then 4 else 3) &&
    tokens.length == (if reward then 1 else 0) &&
    tokens.all (fun id => (resolved.obj? id).any (fun obj => obj.counterCount .steam == 2))

#guard [false, true].all fun driverCard => [false, true].all fun pay => driverReward driverCard pay == some true

private def crash (scrapCog pay : Bool) : Option Bool := do
  let card := OMN.OMN_239_Y
  let token := DYN.DYN_243
  let (s, source) ← placeInHand (board [card, token, driver, cog]) payer card
  let (s, material) ← placeCard s payer .graveyard (if scrapCog then cog else driver)
  let attacked ← scrapAndAttack s source material pay
  let loaded ← resolveSingleTrigger attacked
  let link ← loaded.combat.bind CombatChain.activeLink?
  return card.wfBool && attacked.pendingTriggers.length == 1 &&
    linkHasKeyword loaded link .goAgain == pay &&
    controlledPermanentCount loaded payer token.id == (if pay && scrapCog then 1 else 0)

#guard [false, true].all fun cogCard => [false, true].all fun pay => crash cogCard pay == some true

end FabTest.BoostAndScrap
