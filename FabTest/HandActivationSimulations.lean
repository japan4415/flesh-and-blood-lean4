module

import FabCards.HVY
import FabCards.HNT
import FabCards.MPW
import FabCards.OMN
import FabCards.ROS
import FabTest.CruSimulationFixtures
meta import FabCards.HVY
meta import FabCards.HNT
meta import FabCards.MPW
meta import FabCards.OMN
meta import FabCards.ROS
meta import FabTest.CruSimulationFixtures

namespace FabTest.HandActivationSimulations

open Fab FabTest.CruSimulationFixtures

private def hero := FabCards.WTR.WTR_076
private def otherHero := FabCards.WTR.WTR_038
private def flow := FabCards.OMN.OMN_203

private def board (cards : List CardDef) (resources : Nat := 0) : Option (GameState × ObjId × ObjId) := do
  let initial : GameState :=
    { config := .ccDuel, cards := ⟨hero :: otherHero :: cards⟩, turn := 3, active := some payer
      turnOrder := [payer, opponent], phase := .actionPhase, pending := [.priority payer 0] }
  let funded := ((initial.setLife payer 20).setLife opponent 20).setPool payer { resources }
  let (ours, home) ← placeCard funded payer .hero hero
  let (both, away) ← placeCard ours opponent .hero otherHero
  return (both, home, away)

private def activate (source : ObjId) (target : Option ObjId := none) (who : PlayerId := payer) : Action :=
  ⟨.player who, .activateAbility source 0 target⟩

private def discarded (s : GameState) (events : List Event) (p : PlayerId) (card : CardDef) : Bool :=
  (s.zone (.player p .graveyard)).any fun id =>
    events.contains (.discarded p id) && (s.cardDefOf? id).any (·.id == card.id)

private def discardForToken (card token : CardDef) : Option Bool := do
  let (s, _, _) ← board [card, token]
  let (s, source) ← placeInHand s opponent card
  let (s, arsenal) ← placeCard s opponent .arsenal card
  let s := { s with pending := [.priority opponent 0] }
  let (paid, events) ← (step 64 s (activate source (who := opponent))).toOption
  let after ← runActions paid passBoth.reverse
  return discarded paid events opponent card &&
    !(s.zone (.player payer .hand)).contains source && paid.zone .stack != [] &&
    !(legalActions s).contains (activate arsenal (who := opponent)) &&
    after.zone (.player opponent .hand) == [] && controlledPermanentCount after opponent token.id == 1 &&
    after.poolOf opponent == s.poolOf opponent

#guard [FabCards.HVY.HVY_143_R, FabCards.HVY.HVY_144_Y, FabCards.HVY.HVY_145_B].all fun card =>
  discardForToken card FabCards.TCC.TCC_105 == some true
#guard [FabCards.HVY.HVY_163_R, FabCards.HVY.HVY_164_Y, FabCards.HVY.HVY_165_B].all fun card =>
  discardForToken card FabCards.HVY.HVY_240 == some true
#guard [FabCards.HVY.HVY_186_R, FabCards.HVY.HVY_187_Y, FabCards.HVY.HVY_188_B].all fun card =>
  discardForToken card FabCards.TCC.TCC_107 == some true
#guard discardForToken FabCards.MPW.MPW_045_R FabCards.MPW.MPW_135 == some true
#guard discardForToken FabCards.MPW.MPW_051_R FabCards.MPW.MPW_134 == some true

private def mark (card : CardDef) : Option Bool := do
  let (s, self, other) ← board [card]
  let (s, source) ← placeInHand s payer card
  let act := activate source (some other)
  let (paid, events) ← (step 64 s act).toOption
  let [layer] ← some (paid.zone .stack) | none
  let result ← runActions paid passBoth
  return events.contains (.targetedHero layer opponent) && discarded paid events payer card &&
    result.markedPlayers.contains opponent && !result.markedPlayers.contains payer &&
    !(legalActions s).contains (activate source (some self)) &&
    !(legalActions s).contains (activate source none)

#guard [FabCards.HNT.HNT_044_R, FabCards.HNT.HNT_045_Y, FabCards.HNT.HNT_046_B,
        FabCards.HNT.HNT_232_R, FabCards.HNT.HNT_233_Y, FabCards.HNT.HNT_234_B].all
  fun card => mark card == some true

private def duality (card : CardDef) (selfTarget removeTarget : Bool) : Option Bool := do
  let (s, self, other) ← board [card, flow] 1
  let (s, source) ← placeInHand s payer card
  let target := if selfTarget then self else other
  let targetPlayer := if selfTarget then payer else opponent
  let (paid, events) ← (step 64 s (activate source (some target))).toOption
  let [layer] ← some (paid.zone .stack) | none
  let resolving := if !removeTarget then paid else
    paid.setZone (.player targetPlayer .hero) []
  let result ← runActions resolving passBoth
  return discarded paid events payer card && events.contains (.targetedHero layer targetPlayer) &&
    paid.poolOf payer == {} && result.lifeOf targetPlayer == (if removeTarget then 20 else 19) &&
    controlledPermanentCount result payer flow.id == (if removeTarget then 0 else 1)

#guard [FabCards.OMN.OMN_015_R, FabCards.OMN.OMN_016_Y, FabCards.OMN.OMN_017_B,
        FabCards.OMN.OMN_077_R, FabCards.OMN.OMN_078_Y, FabCards.OMN.OMN_079_B,
        FabCards.OMN.OMN_121_R, FabCards.OMN.OMN_122_Y, FabCards.OMN.OMN_123_B].all
  fun card => duality card false false == some true
#guard duality FabCards.OMN.OMN_015_R true false == some true
#guard duality FabCards.OMN.OMN_015_R false true == some true

private def pitchForDuality : Option Bool := do
  let card := FabCards.OMN.OMN_015_R
  let pitch := FabCards.WTR.WTR_203_R
  let (s, _, target) ← board [card, pitch, flow]
  let (only, source) ← placeInHand s payer card
  let act := activate source (some target)
  let (ready, pitchId) ← placeInHand only payer pitch
  let choosing ← runActions ready [act]
  let actualPitch : Action := ⟨.player payer, .pitchCard pitchId⟩
  let illegalPitch : Action := ⟨.player payer, .pitchCard source⟩
  let returned ← runActions choosing [⟨.player payer, .cancelPlay⟩]
  let (paid, events) ← (step 64 choosing actualPitch).toOption
  let settled ← runActions paid passBoth
  return !(legalActions only).contains act && !(legalActions choosing).contains illegalPitch &&
    ((step 64 choosing illegalPitch).toOption).isNone &&
    (legalActions choosing).contains actualPitch && discarded paid events payer card &&
    returned.zone (.player payer .hand) == ready.zone (.player payer .hand) &&
    returned.zone .stack == [] && returned.poolOf payer == ready.poolOf payer &&
    (paid.zone (.player payer .pitch)).length == 1 && settled.lifeOf opponent == 19 &&
    controlledPermanentCount settled payer flow.id == 1

#guard pitchForDuality == some true

private def fruit (card : CardDef) : Option Bool := do
  let (s, _, _) ← board [card]
  let (ready, source) ← placeInHand s payer card
  let (paid, events) ← (step 64 ready (activate source)).toOption
  let result ← runActions paid passBoth
  return discarded paid events payer card && result.lifeOf payer == 22 &&
    result.lifeGainsThisTurn.contains (payer, 2)

#guard [FabCards.ROS.ROS_055_R, FabCards.ROS.ROS_056_Y, FabCards.ROS.ROS_057_B].all
  fun card => fruit card == some true

private def shield (card : CardDef) : Option Bool := do
  let spell := FabCards.UPR.UPR_127_R
  let (s, self, _) ← board [card, spell]
  let (s, source) ← placeInHand s payer card
  let (s, spellId) ← placeInHand s opponent spell
  let ready : GameState := { s.setPool opponent { actionPoints := 1, resources := 5 } with
    active := some opponent, pending := [.priority opponent 0] }
  let spellReady ← runActions ready [⟨.player opponent, .playCard spellId⟩, ⟨.player opponent, .pickObjectTarget self⟩,
    ⟨.player opponent, .pass⟩]
  let (paid, events) ← (step 64 spellReady (activate source)).toOption
  let settled ← runActions paid (passBoth ++ passBoth.reverse)
  return discarded paid events payer card && settled.lifeOf payer == 18 &&
    settled.arcaneDamageDealtTo opponent payer == 2

#guard [FabCards.ROS.ROS_104_R, FabCards.ROS.ROS_105_Y, FabCards.ROS.ROS_106_B].all
  fun card => shield card == some true

end FabTest.HandActivationSimulations
