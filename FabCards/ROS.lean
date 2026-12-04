module

public import FabCards.ROS.Meta
public import FabCards.ELE
public import FabCards.ARC
public import FabCards.DYN
public import FabCards.HVY
public import FabCards.UPR

@[expose] public section

namespace FabCards.ROS

open Fab FabCards.ROS.Meta

/-- A departing Sigil creates the corresponding Embodiment. -/
def sigilEmbodiment (card : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard card [.triggered .onLeaveArena false none none {
    body := .prim (.createToken .controller token 1) }]

/-- Sigil of Sanctuary creates Embodiment of Earth. -/
def ROS_045_B : CardDef := { sigilEmbodiment ROS_045_B_meta ELE.ELE_109.id with status := .full }

/-- Electromagnetic Somersault lets its caster return up to two chosen attack actions at link resolution. -/
def electromagneticSomersault (card : CardDef) (minimum : Nat) : CardDef :=
  let filter : CardFilter := { types := [.action], subtypes := [.attack], minCost := some minimum }
  WTR.draftCard card [] (some { body := .prim (.chooseDefendingCardMove (.returnAtLinkResolution []) filter) })

/-- Electromagnetic Somersault (red) accepts attack actions of base cost zero or greater. -/
def ROS_085_R : CardDef := { electromagneticSomersault ROS_085_R_meta 0 with status := .full }

/-- Electromagnetic Somersault (yellow) accepts attack actions of base cost one or greater. -/
def ROS_086_Y : CardDef := { electromagneticSomersault ROS_086_Y_meta 1 with status := .full }

/-- Electromagnetic Somersault (blue) accepts attack actions of base cost two or greater. -/
def ROS_087_B : CardDef := { electromagneticSomersault ROS_087_B_meta 2 with status := .full }

/-- Sigil of Conductivity creates Embodiment of Lightning. -/
def ROS_088_B : CardDef := { sigilEmbodiment ROS_088_B_meta ELE.ELE_110.id with status := .full }

/-- Give a Meld card its left effect and the shared Life effect. -/
def meldWithLife (card : CardDef) (left : Effect) (targets : List TargetSpec := []) : CardDef :=
  let life : EffectDef := { body := .prim (.gainLife .controller (.const 1)) }
  { card with
    front := { card.front with playEffect := some { targets, body := left } }
    splitRight := card.splitRight.map fun face => { face with playEffect := some life } }

/-- Thistle Bloom counts the controller's accumulated life gains, including Life when melded. -/
def ROS_005_Y : CardDef :=
  let create := Effect.prim (.createTokenAmount .controller ARC.runechantToken.id (.lifeGainedThisTurn .controller))
  { meldWithLife ROS_005_Y_meta create with status := .full }

/-- Arcane Seeds creates two Runechants separately. Life gains one life. -/
def ROS_006_R : CardDef :=
  let chant := Effect.prim (.createToken .controller ARC.runechantToken.id 1)
  { meldWithLife ROS_006_R_meta (.seqL [chant, chant]) with status := .full }

/-- Heartbeat of Candlehold gains one life three times. -/
def ROS_016_B : CardDef := { WTR.draftCard ROS_016_B_meta [] (some {
    body := .seqL (List.replicate 3 (.prim (.gainLife .controller (.const 1)))) }) with status := .full }

/-- A successful attack hit creates the indicated aura token. -/
def createOnHit (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none { body := .prim (.createToken .controller token 1) }]

/-- Earth Form, red. -/
def ROS_036_R : CardDef := { createOnHit ROS_036_R_meta ELE.ELE_109.id with status := .full }

/-- Earth Form, yellow. -/
def ROS_037_Y : CardDef := { createOnHit ROS_037_Y_meta ELE.ELE_109.id with status := .full }

/-- Earth Form, blue. -/
def ROS_038_B : CardDef := { createOnHit ROS_038_B_meta ELE.ELE_109.id with status := .full }

/-- Lightning Form, red. -/
def ROS_082_R : CardDef := { createOnHit ROS_082_R_meta ELE.ELE_110.id with status := .full }

/-- Lightning Form, yellow. -/
def ROS_083_Y : CardDef := { createOnHit ROS_083_Y_meta ELE.ELE_110.id with status := .full }

/-- Lightning Form, blue. -/
def ROS_084_B : CardDef := { createOnHit ROS_084_B_meta ELE.ELE_110.id with status := .full }

/-- Harvest Season is consumed at the start of action phase to gain life. -/
def harvest (base : CardDef) (life : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfActionPhase false none none { body := .seqL [
    .prim (.destroy .self_), .prim (.gainLife .controller (.const life)) ] }]

/-- Harvest Season, red. -/
def ROS_061_R : CardDef := { harvest ROS_061_R_meta 3 with status := .full }

/-- Harvest Season, yellow. -/
def ROS_062_Y : CardDef := { harvest ROS_062_Y_meta 2 with status := .full }

/-- Harvest Season, blue. -/
def ROS_063_B : CardDef := { harvest ROS_063_B_meta 1 with status := .full }

/-- Gain the increased amount if four Earth cards are in the controller's banished zone. -/
def fertile (base : CardDef) (life : Nat) : CardDef :=
  let earth : CardFilter := { supertypes := [.talent .earth] }
  let gain (amount : Nat) := Effect.prim (.gainLife .controller (.const amount))
  WTR.draftCard base [] (some {
    body := .ifThen (.zoneCountGe .controller .banished earth 4) (gain life) (gain 2) })

/-- Fertile Ground, red. -/
def ROS_067_R : CardDef := { fertile ROS_067_R_meta 5 with status := .full }

/-- Fertile Ground, yellow. -/
def ROS_068_Y : CardDef := { fertile ROS_068_Y_meta 4 with status := .full }

/-- Fertile Ground, blue. -/
def ROS_069_B : CardDef := { fertile ROS_069_B_meta 3 with status := .full }

/-- Fry, blue, uses printed Go Again. -/
def ROS_094_B : CardDef := { ROS_094_B_meta with status := .full }

/-- Boost the next attack action with a printed cost of one or less. -/
def electrostatic (base : CardDef) (power : Nat) : CardDef :=
  let attack := { CardFilter.attackAction with maxCost := some 1 }
  WTR.draftCard base [] (some { body := .grant (.nextCardPlayed attack) (.addPower (.const power)) .thisTurn })

/-- Electrostatic Discharge, red. -/
def ROS_110_R : CardDef := { electrostatic ROS_110_R_meta 3 with status := .full }

/-- Electrostatic Discharge, yellow. -/
def ROS_111_Y : CardDef := { electrostatic ROS_111_Y_meta 2 with status := .full }

/-- Electrostatic Discharge, blue. -/
def ROS_112_B : CardDef := { electrostatic ROS_112_B_meta 1 with status := .full }

/-- Runehold Release creates a Runechant at action speed. -/
def ROS_116 : CardDef := { WTR.draftCard ROS_116_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
      body := .prim (.createToken .controller ARC.runechantToken.id 1) }] with status := .full }

/-- Create a Runechant as this attack resolves into the attack step. -/
def hocus (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .prim (.createToken .controller ARC.runechantToken.id 1) }]

/-- Hocus Pocus, red. -/
def ROS_143_R : CardDef := { hocus ROS_143_R_meta with status := .full }

/-- Hocus Pocus, yellow. -/
def ROS_144_Y : CardDef := { hocus ROS_144_Y_meta with status := .full }

/-- Hocus Pocus, blue. -/
def ROS_145_B : CardDef := { hocus ROS_145_B_meta with status := .full }

/-- Arcanite Fortress uses the live number of Arcanite equipment for defense and Spellvoid. -/
def ROS_211 : CardDef :=
  let base := { ROS_211_meta with front := { ROS_211_meta.front with
    keywords := [.spellvoidByEquipmentName "Arcanite", .guardwell] } }
  { WTR.draftCard base [.static_ none .self_ (.defineDefense (.controlledEquipmentWithName "Arcanite"))]
    with status := .full }

/-- Widow Veil Respirator uses Arcane Barrier and Spellvoid. -/
def ROS_239 : CardDef := { ROS_239_meta with status := .full }

/-- Widow Back Abdomen uses Arcane Barrier and Spellvoid. -/
def ROS_240 : CardDef := { ROS_240_meta with status := .full }

/-- Widow Claw Tarsus uses Arcane Barrier and Spellvoid. -/
def ROS_241 : CardDef := { ROS_241_meta with status := .full }

/-- Widow Web Crawler uses Arcane Barrier and Spellvoid. -/
def ROS_242 : CardDef := { ROS_242_meta with status := .full }

/-- Gustwave of the Second Wind gains Go Again when its Combo is active. -/
def ROS_245_R : CardDef := { WTR.draftCard ROS_245_R_meta [] (some {
    body := .ifThen (.prevChainLinkNamed "Surging Strike")
      (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) .nop }) with status := .full }

/-- Adaptive Dissolver can change its occupied armor slot. -/
def ROS_246 : CardDef :=
  { WTR.draftCard ROS_246_meta [WTR.modularEquipmentAction] with status := .full }

/-- Calming Gesture deploys a Spectral Shield while retaining its printed Arcane Barrier until destroyed. -/
def ROS_250 : CardDef := { WTR.draftCard ROS_250_meta [
    .activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {
      body := .prim (.createToken .controller ⟨"MON_104"⟩ 1) }] with status := .full }

/-- Aether Bindings amps once for each controlled Sigil Aura that leaves the arena this turn. -/
def ROS_163 : CardDef := { WTR.draftCard ROS_163_meta [
  .activated .instant false {} [{ cost := .destroySelf }] none false {
    body := .ampOnAuraDepartureThisTurn { nameContains := some "Sigil" } 1 } ] with status := .full }

/-- The three separate tokens represented by the perforated ROS257 printing. -/
def perforatedTokenCardIds : List CardId := [ELE.ELE_109.id, ELE.ELE_110.id, ARC.runechantToken.id]

/-- A Sigil destroys itself during its controller's action phase and rewards leaving the arena. -/
def sigilThatCreatesToken (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) },
    .triggered .onLeaveArena false none none { body := .prim (.createToken .controller token 1) }]

/-- Sigil of Lightning leaves an Embodiment of Lightning. -/
def ROS_113_B : CardDef :=
  { sigilThatCreatesToken ROS_113_B_meta ELE.ELE_110.id with status := .full }

/-- Sigil of Forethought leaves a Ponder token. -/
def ROS_210_B : CardDef :=
  { sigilThatCreatesToken ROS_210_B_meta DYN.DYN_244.id with status := .full }

/-- Give an attack a hand ability that can be used during either player's priority. -/
def handInstant (base : CardDef) (body : Effect) : CardDef :=
  WTR.draftCard base [.discardFromHand { body }]

/-- Fruits of the Forest, red. -/
def ROS_055_R : CardDef :=
  { handInstant ROS_055_R_meta (.prim (.gainLife .controller (.const 2))) with status := .full }

/-- Fruits of the Forest, yellow. -/
def ROS_056_Y : CardDef :=
  { handInstant ROS_056_Y_meta (.prim (.gainLife .controller (.const 2))) with status := .full }

/-- Fruits of the Forest, blue. -/
def ROS_057_B : CardDef :=
  { handInstant ROS_057_B_meta (.prim (.gainLife .controller (.const 2))) with status := .full }

/-- Trip the Light Fantastic, red. -/
def ROS_104_R : CardDef :=
  { handInstant ROS_104_R_meta (.prim (.preventNextDamage .controller (.const 2) .thisTurn none)) with status := .full }

/-- Trip the Light Fantastic, yellow. -/
def ROS_105_Y : CardDef :=
  { handInstant ROS_105_Y_meta (.prim (.preventNextDamage .controller (.const 2) .thisTurn none)) with status := .full }

/-- Trip the Light Fantastic, blue. -/
def ROS_106_B : CardDef :=
  { handInstant ROS_106_B_meta (.prim (.preventNextDamage .controller (.const 2) .thisTurn none)) with status := .full }

/-- Register an Amp replacement for the controller's next arcane damage event. -/
def ampAction (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.amp .controller amount) })

/-- Sacrifice Hold Focus to amplify the next arcane damage event. -/
def ROS_165 : CardDef :=
  { WTR.draftCard ROS_165_meta [.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
    none true { body := .prim (.amp .controller 1) }] with status := .full }

/-- Deal arcane damage to the declared hero or non-hero living card. -/
def arcaneToLiving (amount : Nat) : Effect :=
  .prim (.dealDamageToLiving .arcane (.slot 0) (.const (Int.ofNat amount)))

/-- The spell targets a living object and may instead be discarded to Amp. -/
def discardableArcaneAmp (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [.discardFromHand { body := .prim (.amp .controller 1) }]
    (some { targets := [{ kind := .livingCard }], body := arcaneToLiving amount })

/-- High Voltage amplifies one subsequent event. -/
def ROS_078_B : CardDef := { ampAction ROS_078_B_meta 1 with status := .full }

/-- After the next instant card on this link, offer to return the selected low-cost aura or aura token. -/
def blastToOblivion (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .onNextInstantCardThisLink (.may (.prim (.moveCard (.slot 0) .hand .top false)) .nop)
      (some { maxCost := some 1, tokensIgnoreMaxCost := true }) }]

/-- Blast to Oblivion, red. -/
def ROS_079_R : CardDef := { blastToOblivion ROS_079_R_meta with status := .full }

/-- Blast to Oblivion, yellow. -/
def ROS_080_Y : CardDef := { blastToOblivion ROS_080_Y_meta with status := .full }

/-- Blast to Oblivion, blue. -/
def ROS_081_B : CardDef := { blastToOblivion ROS_081_B_meta with status := .full }

/-- Gone in a Flash can return itself on the next instant card played on its link. -/
def ROS_076_R : CardDef := { WTR.draftCard ROS_076_R_meta [.triggered .onAttack false none none {
    body := .onNextInstantCardThisLink (.may (.prim (.moveCard .self_ .hand .top false)) .nop) }]
  with status := .full }

/-- Exploding Aether, red. -/
def ROS_192_R : CardDef := { ampAction ROS_192_R_meta 3 with status := .full }

/-- Exploding Aether, yellow. -/
def ROS_193_Y : CardDef := { ampAction ROS_193_Y_meta 2 with status := .full }

/-- Exploding Aether, blue. -/
def ROS_194_B : CardDef := { ampAction ROS_194_B_meta 1 with status := .full }

/-- Arcane Twining, red. -/
def ROS_186_R : CardDef := { discardableArcaneAmp ROS_186_R_meta 3 with status := .full }

/-- Arcane Twining, yellow. -/
def ROS_187_Y : CardDef := { discardableArcaneAmp ROS_187_Y_meta 2 with status := .full }

/-- Arcane Twining, blue. -/
def ROS_188_B : CardDef := { discardableArcaneAmp ROS_188_B_meta 1 with status := .full }

/-- Photon Splicing, red. -/
def ROS_204_R : CardDef := { discardableArcaneAmp ROS_204_R_meta 4 with status := .full }

/-- Photon Splicing, yellow. -/
def ROS_205_Y : CardDef := { discardableArcaneAmp ROS_205_Y_meta 3 with status := .full }

/-- Photon Splicing, blue. -/
def ROS_206_B : CardDef := { discardableArcaneAmp ROS_206_B_meta 2 with status := .full }

/-- Destroy a controlled aura to make the hit hero discard a card. -/
def ROS_117_R : CardDef :=
  let reward := Effect.prim (.discardChoice .defendingHero .any (.const 1))
  { WTR.draftCard ROS_117_R_meta [.triggered .onHitHero false none none {
    body := .destroyPermanentChoice .controller { subtypes := [.aura] } true reward .nop }]
    with status := .full }

/-- On attack and on hit, a controller can exchange an aura for a Runechant. -/
def splinteringDeadwood (base : CardDef) : CardDef :=
  let reward := Effect.prim (.createToken .controller ARC.runechantToken.id 1)
  let ability : EffectDef := { body := .destroyPermanentChoice .controller { subtypes := [.aura] } true reward .nop }
  WTR.draftCard base [.triggered .onAttack false none none ability, .triggered .onHit false none none ability]

/-- Splintering Deadwood, red. -/
def ROS_121_R : CardDef := { splinteringDeadwood ROS_121_R_meta with status := .full }

/-- Splintering Deadwood, yellow. -/
def ROS_122_Y : CardDef := { splinteringDeadwood ROS_122_Y_meta with status := .full }

/-- Splintering Deadwood, blue. -/
def ROS_123_B : CardDef := { splinteringDeadwood ROS_123_B_meta with status := .full }


/-- Rotwood Reaper checks Aura activity for the source's current attack power. -/
def ROS_003 : CardDef :=
  { WTR.draftCard ROS_003_meta [
    WTR.weaponAttackAbility 2,
    .static_ (some .auraActivityThisTurn) .self_ (.addPower (.const 2))
  ] with status := .full }

/-- Vantage Point, red. -/
def ROS_124_R : CardDef :=
  { WTR.draftCard ROS_124_R_meta [.static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .overpower)] with status := .full }

/-- Vantage Point, yellow. -/
def ROS_125_Y : CardDef :=
  { WTR.draftCard ROS_125_Y_meta [.static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .overpower)] with status := .full }

/-- Vantage Point, blue. -/
def ROS_126_B : CardDef :=
  { WTR.draftCard ROS_126_B_meta [.static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .overpower)] with status := .full }

/-- Hit the High Notes, red. -/
def ROS_140_R : CardDef :=
  { WTR.draftCard ROS_140_R_meta [.static_ (some .auraActivityThisTurn) .self_ (.addPower (.const 2))] with status := .full }

/-- Hit the High Notes, yellow. -/
def ROS_141_Y : CardDef :=
  { WTR.draftCard ROS_141_Y_meta [.static_ (some .auraActivityThisTurn) .self_ (.addPower (.const 2))] with status := .full }

/-- Hit the High Notes, blue. -/
def ROS_142_B : CardDef :=
  { WTR.draftCard ROS_142_B_meta [.static_ (some .auraActivityThisTurn) .self_ (.addPower (.const 2))] with status := .full }

/-- Runerager Swarm, red. -/
def ROS_149_R : CardDef :=
  { WTR.draftCard ROS_149_R_meta [.static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Runerager Swarm, yellow. -/
def ROS_150_Y : CardDef :=
  { WTR.draftCard ROS_150_Y_meta [.static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Runerager Swarm, blue. -/
def ROS_151_B : CardDef :=
  { WTR.draftCard ROS_151_B_meta [.static_ (some .auraActivityThisTurn) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- A Sigil expires at the next action phase and generates its departure effect from any cause. -/
def expiringSigil (base : CardDef) (departure : Effect) : CardDef :=
  WTR.draftCard base [
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) },
    .triggered .onLeaveArena false none none { body := departure } ]

/-- Sigil of Brilliance draws as it leaves the arena. -/
def ROS_022_Y : CardDef := { expiringSigil ROS_022_Y_meta (.prim (.draw .controller (.const 1)))
  with status := .full }

/-- Sigil of Earth leaves an Embodiment of Earth behind. -/
def ROS_070_B : CardDef := { expiringSigil ROS_070_B_meta (.prim (.createToken .controller ELE.ELE_109.id 1))
  with status := .full }

/-- Sigil of Deadwood creates a Runechant on departure. -/
def ROS_161_B : CardDef := { expiringSigil ROS_161_B_meta (.prim (.createToken .controller ARC.ARC_112.id 1))
  with status := .full }

/-- Sigil of Cycles discards a chosen card and then draws on departure. -/
def ROS_226_B : CardDef := { expiringSigil ROS_226_B_meta (.seqL [
    .prim (.discardChoice .controller .any (.const 1)), .prim (.draw .controller (.const 1)) ])
  with status := .full }

/-- Flittering Charge, red. -/
def ROS_089_R : CardDef :=
  { WTR.draftCard ROS_089_R_meta [.static_ (some (.playedInstantCardOnLink false)) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Flittering Charge, yellow. -/
def ROS_090_Y : CardDef :=
  { WTR.draftCard ROS_090_Y_meta [.static_ (some (.playedInstantCardOnLink false)) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Flittering Charge, blue. -/
def ROS_091_B : CardDef :=
  { WTR.draftCard ROS_091_B_meta [.static_ (some (.playedInstantCardOnLink false)) .self_ (.grantKeyword .goAgain)] with status := .full }

/-- Gain life using the number of the controller's same-named cards already in their graveyard. -/
def countYourBlessings (base : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard base [] (some {
    body := .prim (.gainLife .controller (.zoneCountPlus .controller .graveyard
      { nameIn := [base.front.name] } amount)) })

/-- Count Your Blessings, red. -/
def ROS_223_R : CardDef := { countYourBlessings ROS_223_R_meta 3 with status := .full }

/-- Count Your Blessings, yellow. -/
def ROS_224_Y : CardDef := { countYourBlessings ROS_224_Y_meta 2 with status := .full }

/-- Count Your Blessings, blue. -/
def ROS_225_B : CardDef := { countYourBlessings ROS_225_B_meta 1 with status := .full }

/-- Raise this attack's power after its controller deals arcane damage -/
def arcanicSpike (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.dealtArcaneDamageThisTurn false)) .self_ (.addPower (.const 2))]

/-- Arcanic Spike, red. -/
def ROS_134_R : CardDef := { arcanicSpike ROS_134_R_meta with status := .full }

/-- Arcanic Spike, yellow. -/
def ROS_135_Y : CardDef := { arcanicSpike ROS_135_Y_meta with status := .full }

/-- Arcanic Spike, blue. -/
def ROS_136_B : CardDef := { arcanicSpike ROS_136_B_meta with status := .full }

/-- Trailblazing Aether, red. -/
def ROS_207_R : CardDef :=
  { ARC.surgeGoAgain ROS_207_R_meta 3 with status := .full }

/-- Trailblazing Aether, yellow. -/
def ROS_208_Y : CardDef :=
  { ARC.surgeGoAgain ROS_208_Y_meta 2 with status := .full }

/-- Trailblazing Aether, blue. -/
def ROS_209_B : CardDef :=
  { ARC.surgeGoAgain ROS_209_B_meta 1 with status := .full }

/-- Strong Yield converts to a next-attack power bonus at the start of the action phase. -/
def strongYield (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfActionPhase false none none {
    body := .seqL [.prim (.destroy .self_),
      .grant (.nextAttack .any) (.addPower (.const amount)) .thisTurn] }]

/-- Strong Yield, red. -/
def ROS_064_R : CardDef := { strongYield ROS_064_R_meta 3 with status := .full }

/-- Strong Yield, yellow. -/
def ROS_065_Y : CardDef := { strongYield ROS_065_Y_meta 2 with status := .full }

/-- Strong Yield, blue. -/
def ROS_066_B : CardDef := { strongYield ROS_066_B_meta 1 with status := .full }

/-- Face Purgatory rewards simultaneous attack and non-attack defenders. -/
def ROS_114 : CardDef :=
  { WTR.defendTogether ROS_114_meta [{ filter := .attackAction },
    { filter := { types := [.action], excludeSubtypes := [.attack] } }] (.seqL [
    .prim (.discardChoice .attackingHero .any (.const 1)), .prim (.draw .controller (.const 1)) ]) with status := .full }

/-- Will of Arcana amps the next arcane damage effect when it is pitched. -/
def ROS_000_B : CardDef :=
  { WTR.draftCard ROS_000_B_meta [.triggered .onPitch false none none {
      body := .prim (.amp .controller 1) }] with status := .full }

/-- Scale arcane damage with controlled Sigil auras and shuffle them on Surge. -/
def glyphOverlay (base : CardDef) (damage : Nat) : CardDef :=
  let sigils : CardFilter := { subtypes := [.aura], nameContains := some "Sigil" }
  let hit := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.controlledPermanentCountPlus sigils damage))
  let surge := Effect.seqL [
    .prim (.gainLife .controller (.const 1)),
    .prim (.shufflePublicCards .allControlledPermanents sigils)]
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [hit, .ifThen (.sourceDealtArcaneAtLeast (damage + 1)) surge .nop] })

/-- Glyph Overlay, red. -/
def ROS_173_R : CardDef := { glyphOverlay ROS_173_R_meta 3 with status := .full }

/-- Glyph Overlay, yellow. -/
def ROS_174_Y : CardDef := { glyphOverlay ROS_174_Y_meta 2 with status := .full }

/-- Glyph Overlay, blue. -/
def ROS_175_B : CardDef := { glyphOverlay ROS_175_B_meta 1 with status := .full }

/-- The caster chooses an aura of the target hero if the spell exceeds its printed damage. -/
def popTheBubble (base : CardDef) (damage : Nat) : CardDef :=
  let hit := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const (Int.ofNat damage)))
  let surge := Effect.destroyPermanentChoice .controller { subtypes := [.aura] } false .nop .nop
    (some (.ownerOfSlot 0))
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [hit, .ifThen (.sourceDealtArcaneAtLeast (damage + 1)) surge .nop] })

/-- Pop the Bubble, red. -/
def ROS_176_R : CardDef := { popTheBubble ROS_176_R_meta 3 with status := .full }

/-- Pop the Bubble, yellow. -/
def ROS_177_Y : CardDef := { popTheBubble ROS_177_Y_meta 2 with status := .full }

/-- Pop the Bubble, blue. -/
def ROS_178_B : CardDef := { popTheBubble ROS_178_B_meta 1 with status := .full }

/-- Sigil of the Arknight reveals the top card and takes it only if it is an attack action. -/
def ROS_133_B : CardDef := { expiringSigil ROS_133_B_meta
    (.prim (.revealTopToHandIf .controller .attackAction)) with status := .full }

/-- Sigil of Temporal Manipulation permits the banished non-attack action at instant speed. -/
def ROS_182_B : CardDef :=
  let actions : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { expiringSigil ROS_182_B_meta (.prim (.banishTopForInstantIf .controller actions)) with status := .full }

/-- Sigil of Fyendal restores one life when it leaves the arena. -/
def ROS_230_B : CardDef := { expiringSigil ROS_230_B_meta
    (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Hood of Second Thoughts activates after its controller takes damage. -/
def ROS_212 : CardDef := { ELE.preventAfterTakingDamage ROS_212_meta with status := .full }

/-- Bruised Leather activates after its controller takes damage. -/
def ROS_213 : CardDef := { ELE.preventAfterTakingDamage ROS_213_meta with status := .full }

/-- Four Finger Gloves activates after its controller takes damage. -/
def ROS_214 : CardDef := { ELE.preventAfterTakingDamage ROS_214_meta with status := .full }

/-- Resolve a Decompose effect when the attack goes on the combat chain. -/
def attackDecompose (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none { body := .decompose reward }]

/-- Declare an optional aura before deciding whether to Decompose. -/
def summersFall (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none {
    targets := [{ kind := .anyAura, minCount := 0 }]
    body := .decompose (.prim (.moveCard (.slot 0) .deck .bottom false)) }]

/-- Summer's Fall, red. -/
def ROS_039_R : CardDef := { summersFall ROS_039_R_meta with status := .full }

/-- Summer's Fall, yellow. -/
def ROS_040_Y : CardDef := { summersFall ROS_040_Y_meta with status := .full }

/-- Summer's Fall, blue. -/
def ROS_041_B : CardDef := { summersFall ROS_041_B_meta with status := .full }

/-- The four-Earth threshold counts only face-up cards in the controller's banished zone. -/
def fourBanishedEarth : Condition := .publicBanishedSupertypeCountGe (.talent .earth) 4

/-- The attack's bonus tracks face-up Earth cards currently in its controller's banished zone. -/
def earthBanishAttack (base : CardDef) (fromArsenal : Bool) : CardDef :=
  WTR.draftCard base [
    .static_ (some fourBanishedEarth) .self_ (.addPower (.const 4)),
    .triggered .onAttack false none none { body := .decompose (.prim (.eachHeroBottomsCard fromArsenal)) }]

/-- Felling of the Crown puts one card from each hero's hand on their deck bottom. -/
def ROS_031_R : CardDef := { earthBanishAttack ROS_031_R_meta false with status := .full }

/-- Plow Under puts one card from each hero's arsenal on their deck bottom. -/
def ROS_032_Y : CardDef := { earthBanishAttack ROS_032_Y_meta true with status := .full }

/-- Blossoming Decay gains life after Decompose. -/
def blossomingDecay (base : CardDef) : CardDef :=
  attackDecompose base (.prim (.gainLife .controller (.const 1)))

/-- Blossoming Decay, red. -/
def ROS_049_R : CardDef := { blossomingDecay ROS_049_R_meta with status := .full }

/-- Blossoming Decay, yellow. -/
def ROS_050_Y : CardDef := { blossomingDecay ROS_050_Y_meta with status := .full }

/-- Blossoming Decay, blue. -/
def ROS_051_B : CardDef := { blossomingDecay ROS_051_B_meta with status := .full }

/-- Cadaverous Tilling gets +2 power for its chain link after Decompose. -/
def cadaverousTilling (base : CardDef) : CardDef :=
  attackDecompose base (.grant .self_ (.addPower (.const 2)) .thisChainLink)

/-- Cadaverous Tilling, red. -/
def ROS_052_R : CardDef := { cadaverousTilling ROS_052_R_meta with status := .full }

/-- Cadaverous Tilling, yellow. -/
def ROS_053_Y : CardDef := { cadaverousTilling ROS_053_Y_meta with status := .full }

/-- Cadaverous Tilling, blue. -/
def ROS_054_B : CardDef := { cadaverousTilling ROS_054_B_meta with status := .full }

/-- Rootbound Carapace adds to the defending card's defense after Decompose. -/
def rootboundCarapace (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some { body := .decompose (.grant .self_ (.addDefense (.const 1)) .thisChainLink) })

/-- Rootbound Carapace, red. -/
def ROS_042_R : CardDef := { rootboundCarapace ROS_042_R_meta with status := .full }

/-- Rootbound Carapace, yellow. -/
def ROS_043_Y : CardDef := { rootboundCarapace ROS_043_Y_meta with status := .full }

/-- Rootbound Carapace, blue. -/
def ROS_044_B : CardDef := { rootboundCarapace ROS_044_B_meta with status := .full }

/-- Arcane Polarity uses a single gain event with the amount selected by damage history. -/
def arcanePolarity (base : CardDef) (life : Nat) : CardDef :=
  let gain (amount : Nat) := Effect.prim (.gainLife .controller (.const amount))
  WTR.draftCard base [] (some {
    body := .ifThen .receivedArcaneDamageThisTurn (gain life) (gain 1) })

/-- Arcane Polarity, red. -/
def ROS_231_R : CardDef := { arcanePolarity ROS_231_R_meta 4 with status := .full }

/-- Arcane Polarity, yellow. -/
def ROS_232_Y : CardDef := { arcanePolarity ROS_232_Y_meta 3 with status := .full }

/-- Arcane Polarity, blue. -/
def ROS_233_B : CardDef := { arcanePolarity ROS_233_B_meta 2 with status := .full }

/-- Recover a Sigil aura after the spell deals more arcane damage than printed. -/
def etchingsOfArcana (base : CardDef) (damage : Nat) : CardDef :=
  DYN.surgeReward base damage
    (.prim (.recoverGraveyardCard { subtypes := [.aura], nameContains := some "Sigil" } true))

/-- Etchings of Arcana, red. -/
def ROS_189_R : CardDef := { etchingsOfArcana ROS_189_R_meta 3 with status := .full }

/-- Etchings of Arcana, yellow. -/
def ROS_190_Y : CardDef := { etchingsOfArcana ROS_190_Y_meta 2 with status := .full }

/-- Etchings of Arcana, blue. -/
def ROS_191_B : CardDef := { etchingsOfArcana ROS_191_B_meta 1 with status := .full }

/-- Draw two cards on a successful Surge. -/
def openFloodGates (base : CardDef) (damage : Nat) : CardDef :=
  DYN.surgeReward base damage (.prim (.draw .controller (.const 2)))

/-- Open the Flood Gates, red. -/
def ROS_195_R : CardDef := { openFloodGates ROS_195_R_meta 3 with status := .full }

/-- Open the Flood Gates, yellow. -/
def ROS_196_Y : CardDef := { openFloodGates ROS_196_Y_meta 2 with status := .full }

/-- Open the Flood Gates, blue. -/
def ROS_197_B : CardDef := { openFloodGates ROS_197_B_meta 1 with status := .full }

/-- Gain two resources on a successful Surge. -/
def overflowAetherwell (base : CardDef) (damage : Nat) : CardDef :=
  DYN.surgeReward base damage (.prim (.gainResource .controller (.const 2)))

/-- Overflow the Aetherwell, red. -/
def ROS_198_R : CardDef := { overflowAetherwell ROS_198_R_meta 3 with status := .full }

/-- Overflow the Aetherwell, yellow. -/
def ROS_199_Y : CardDef := { overflowAetherwell ROS_199_Y_meta 2 with status := .full }

/-- Overflow the Aetherwell, blue. -/
def ROS_200_B : CardDef := { overflowAetherwell ROS_200_B_meta 1 with status := .full }

/-- Put the resolving spell on its owner's deck bottom on a successful Surge. -/
def perennialAetherbloom (base : CardDef) (damage : Nat) : CardDef :=
  DYN.surgeReward base damage (.prim (.moveCard .self_ .deck .bottom true))

/-- Perennial Aetherbloom, red. -/
def ROS_201_R : CardDef := { perennialAetherbloom ROS_201_R_meta 3 with status := .full }

/-- Perennial Aetherbloom, yellow. -/
def ROS_202_Y : CardDef := { perennialAetherbloom ROS_202_Y_meta 2 with status := .full }

/-- Perennial Aetherbloom, blue. -/
def ROS_203_B : CardDef := { perennialAetherbloom ROS_203_B_meta 1 with status := .full }

/-- Aurora, Shooting Star creates an Embodiment after playing a Lightning card. -/
def ROS_007 : CardDef := { ELE.auroraLightning ROS_007_meta with status := .full }

/-- Oscilio can discard an instant from hand once per turn to draw. -/
def oscilio (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .activated .instant true {} [{ cost := .discardChoice { types := [.instant] } 1 }] none false {
      body := .prim (.draw .controller (.const 1)) }]

/-- Oscilio, Constella Intelligence. -/
def ROS_019 : CardDef := { oscilio ROS_019_meta with status := .full }

/-- Young Oscilio. -/
def ROS_020 : CardDef := { oscilio ROS_020_meta with status := .full }

/-- Create Runechants only if the controller's chosen aura was destroyed. -/
def deadwoodDirge (base : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    body := .destroyPermanentChoice .controller { subtypes := [.aura] } false
      (.prim (.createToken .controller ARC.runechantToken.id count)) .nop })

/-- Deadwood Dirge, red. -/
def ROS_155_R : CardDef := { deadwoodDirge ROS_155_R_meta 3 with status := .full }

/-- Deadwood Dirge, yellow. -/
def ROS_156_Y : CardDef := { deadwoodDirge ROS_156_Y_meta 2 with status := .full }

/-- Deadwood Dirge, blue. -/
def ROS_157_B : CardDef := { deadwoodDirge ROS_157_B_meta 1 with status := .full }

/-- The cloak can be destroyed for a resource while its controller has a Sigil aura. -/
def ROS_164 : CardDef :=
  let sigil : CardFilter := { subtypes := [.aura], nameContains := some "Sigil" }
  { WTR.draftCard ROS_164_meta [
      .activated .instant false {} [{ cost := .destroySelf }] (some (.controlledPermanentCountGe sigil 1)) false {
        body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Move a card from the deck to the graveyard, then shuffle the remaining cards. -/
def ROS_218_B : CardDef :=
  { WTR.draftCard ROS_218_B_meta [] (some {
      body := .prim (.searchDeck .controller .any (some 1) .graveyard false none) }) with status := .full }

/-- Calming Cloak discounts the next aura played this turn. -/
def ROS_249 : CardDef :=
  { WTR.draftCard ROS_249_meta [
      .activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {
        body := .grant (.nextCardCosts { subtypes := [.aura] } 1) (.modifyCost (-2)) .thisTurn }]
    with status := .full }

/-- Fluttersteps permit the next aura action to be played at instant speed when destroyed. -/
def ROS_251 : CardDef :=
  { WTR.draftCard ROS_251_meta [.triggered .onDestroy false none none {
      body := .grant (.player .controller) (.nextCardAsInstant { subtypes := [.aura] }) .thisTurn }]
    with status := .full }

/-- Barkskin checks the Earth threshold when its defense trigger resolves. -/
def ROS_028 : CardDef :=
  { WTR.draftCard ROS_028_meta [.triggered .onDefend false none none {
      body := .ifThen fourBanishedEarth (.prim (.createToken .controller ELE.ELE_109.id 1)) .nop }]
    with status := .full }

/-- Sanctuary of Aria shields against one selected source and is destroyed at the end of the turn. -/
def ROS_027 : CardDef := { UPR.chosenSourceShieldEquipment ROS_027_meta with status := .full }

/-- The helm gains a point of defense while its controller meets the Earth threshold. -/
def ROS_029 : CardDef :=
  { WTR.draftCard ROS_029_meta [.static_ (some fourBanishedEarth) .self_ (.addDefense (.const 1))]
    with status := .full }

/-- The Earth threshold is required to pay for the two-point damage shield. -/
def ROS_030 : CardDef :=
  { WTR.draftCard ROS_030_meta [
      .activated .instant false {} [{ cost := .destroySelf }] (some fourBanishedEarth) false {
        body := .prim (.preventNextDamage .controller (.const 2) .thisTurn) }]
    with status := .full }

/-- Strength of Four Seasons tracks the threshold dynamically during combat. -/
def fourSeasons (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some fourBanishedEarth) .self_ (.addPower (.const 4))]

/-- Strength of Four Seasons, red. -/
def ROS_058_R : CardDef := { fourSeasons ROS_058_R_meta with status := .full }

/-- Strength of Four Seasons, yellow. -/
def ROS_059_Y : CardDef := { fourSeasons ROS_059_Y_meta with status := .full }

/-- Strength of Four Seasons, blue. -/
def ROS_060_B : CardDef := { fourSeasons ROS_060_B_meta with status := .full }

/-- Return up to the indicated number of non-attack actions to the deck, then create a Ponder. -/
def saveTheThought (base : CardDef) (count : Nat) : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.shuffleZoneIntoDeck .controller .graveyard nonAttack (some count) false),
    .prim (.createToken .controller DYN.DYN_244.id 1) ] })

/-- Save the Thought, red. -/
def ROS_179_R : CardDef := { saveTheThought ROS_179_R_meta 3 with status := .full }

/-- Save the Thought, yellow. -/
def ROS_180_Y : CardDef := { saveTheThought ROS_180_Y_meta 2 with status := .full }

/-- Save the Thought, blue. -/
def ROS_181_B : CardDef := { saveTheThought ROS_181_B_meta 1 with status := .full }

/-- Aethertide's Surge destroys one chosen arsenal card only for damage dealt to a hero. -/
def ROS_166_B : CardDef :=
  let destroy := Effect.prim (.destroyOneArsenal (.ownerOfSlot 0))
  let surge := Effect.ifThen (.heroInGame (.ownerOfSlot 0))
    (.ifThen (.sourceDealtArcaneAtLeast 2) destroy .nop) .nop
  { WTR.draftCard ROS_166_B_meta [] (some {
      targets := [{ kind := .livingCard }], body := .seqL [arcaneToLiving 1, surge] }) with status := .full }

/-- Inferno that surges can be played again from its new, face-up banished instance this turn. -/
def ROS_167_R : CardDef :=
  let surge := Effect.ifThen (.sourceDealtArcaneAtLeast 5) (.prim (.banishCardToPlay .self_)) .nop
  { WTR.draftCard ROS_167_R_meta [] (some {
      targets := [{ kind := .livingCard }], body := .seqL [arcaneToLiving 4, surge] }) with status := .full }

/-- On departure the Sigil announces a living-card target, and Amps only if the hit deals damage. -/
def ROS_168_B : CardDef :=
  { WTR.draftCard ROS_168_B_meta [
      .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) },
      .triggered .onLeaveArena false none none {
        targets := [{ kind := .livingCard }],
        body := .seqL [arcaneToLiving 1, .ifThen .sourceDealtArcaneDamage (.prim (.amp .controller 1)) .nop] }]
    with status := .full }

/-- Discard Chorus to increase each arcane damage event from the controller's action and instant cards. -/
def chorus (base : CardDef) (damage : Nat) : CardDef :=
  let cards : CardFilter := { anyTypes := [.action, .instant] }
  let increase := Effect.grant (.allMatching .controller cards)
    (.addDamageFromMatching 1 (some .arcane)) .thisTurn
  WTR.draftCard base [.discardFromHand { body := increase }] (some {
    targets := [{ kind := .livingCard }], body := arcaneToLiving damage })

/-- Chorus of the Amphitheater, red. -/
def ROS_170_R : CardDef := { chorus ROS_170_R_meta 4 with status := .full }

/-- Chorus of the Amphitheater, yellow. -/
def ROS_171_Y : CardDef := { chorus ROS_171_Y_meta 3 with status := .full }

/-- Chorus of the Amphitheater, blue. -/
def ROS_172_B : CardDef := { chorus ROS_172_B_meta 2 with status := .full }

/-- Second Strike checks dealt damage when its attack trigger resolves. -/
def secondStrike (base : CardDef) : CardDef :=
  let bonus := Effect.seqL [
    .grant .self_ (.addPower (.const 1)) .thisChainLink,
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink ]
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .ifThen .dealtDamageThisTurn bonus .nop }]

/-- Second Strike, red. -/
def ROS_101_R : CardDef := { secondStrike ROS_101_R_meta with status := .full }

/-- Second Strike, yellow. -/
def ROS_102_Y : CardDef := { secondStrike ROS_102_Y_meta with status := .full }

/-- Second Strike, blue. -/
def ROS_103_B : CardDef := { secondStrike ROS_103_B_meta with status := .full }

/-- Florian adds a token to each aura-token batch while the Earth threshold is met. -/
def florian (base : CardDef) (earth : Nat) : CardDef :=
  WTR.draftCard base [.static_ (some (.publicBanishedSupertypeCountGe (.talent .earth) earth))
    .self_ (.addAuraTokenCreation 1)]

/-- Florian, Rotwood Harbinger. -/
def ROS_001 : CardDef := { florian ROS_001_meta 8 with status := .full }

/-- Young Florian. -/
def ROS_002 : CardDef := { florian ROS_002_meta 4 with status := .full }

/-- Pay twice X, make X+1 individual token choices, then gain X+1 life. -/
def ROS_004_B : CardDef :=
  let times := NumExpr.xValuePlus 1
  { WTR.draftCard ROS_004_B_meta [] (some { body := .seqL [
      .prim (.chooseTokenRepeatedly [ARC.runechantToken.id, ELE.ELE_109.id] times),
      .prim (.gainLife .controller times) ] }) with status := .full }

/-- The Millennium Tree Amps on entry and at the beginning of its controller's action phase. -/
def ROS_033_R : CardDef :=
  let amp : EffectDef := { body := .prim (.amp .controller 3) }
  { WTR.draftCard ROS_033_R_meta [
      .triggered .onEnterArena false none none amp,
      .triggered .onStartOfActionPhase false none none amp,
      ELE.channelMaintenance (.talent .earth) ] with status := .full }

/-- Malefic Incantation spends one verse on the first attack action play each turn. -/
def maleficIncantation (base : CardDef) (count : Nat) : CardDef :=
  let verse := CounterKind.named "verse"
  let aura := WTR.draftCard base [
    .triggered (.onCountersEmptied verse) false none none { body := .prim (.destroy .self_) },
    .triggered (.onPlayCard .attackAction) true none none {
      body := .ifThen (.sourceCounterLt verse 1) .nop (.seqL [
        .prim (.removeCounter .self_ verse (.const 1)), .prim (.createToken .controller ARC.runechantToken.id 1) ]) }]
  { aura with front := { aura.front with entryCounters := [(verse, count)] } }

/-- Malefic Incantation, red. -/
def ROS_130_R : CardDef := { maleficIncantation ROS_130_R_meta 3 with status := .full }

/-- Malefic Incantation, yellow. -/
def ROS_131_Y : CardDef := { maleficIncantation ROS_131_Y_meta 2 with status := .full }

/-- Malefic Incantation, blue. -/
def ROS_132_B : CardDef := { maleficIncantation ROS_132_B_meta 1 with status := .full }

/-- Rampant Growth counts life gained when that half resolves, including Life when melded. -/
def ROS_017_Y : CardDef :=
  { meldWithLife ROS_017_Y_meta (.prim (.ampAmount .controller (.lifeGainedThisTurn .controller)))
    with status := .full }

/-- Pulsing Aether targets a hero or an Ally. The Life half requires no target. -/
def ROS_018_R : CardDef :=
  { meldWithLife ROS_018_R_meta (arcaneToLiving 4) [{ kind := .livingCard }] with status := .full }

/-- Verdance can turn each gain of life on her turn into one point of arcane damage. -/
def verdance (base : CardDef) (threshold : Nat) : CardDef :=
  let earth := Condition.publicBanishedSupertypeCountGe (.talent .earth) threshold
  WTR.draftCard base [.triggered .onControllerGainsLifeDuringOwnTurn false none (some earth) {
    targets := [{ kind := .livingCard true }], body := .may (arcaneToLiving 1) .nop }]

/-- Verdance, Thorn of the Rose. -/
def ROS_013 : CardDef := { verdance ROS_013_meta 8 with status := .full }

/-- Young Verdance. -/
def ROS_014 : CardDef := { verdance ROS_014_meta 4 with status := .full }

/-- Attach a Shock half to a split card, keeping each half's own targets. -/
def meldWithShock (base : CardDef) (left : Effect) (targets : List TargetSpec := []) : CardDef :=
  let shock := { targets := [{ kind := .livingCard }], body := arcaneToLiving 1 : EffectDef }
  { base with
    front := { base.front with playEffect := some { targets, body := left } }
    splitRight := base.splitRight.map fun face => { face with playEffect := some shock } }

/-- Vaporize chooses an Aura card and Aura tokens using actual opposing-hero arcane damage. -/
def ROS_011_Y : CardDef :=
  let destroy := Effect.prim (.destroyCards .controller (.chooseCostBoundedAuraAndTokens .arcaneDamageToOpposingHeroes))
  { meldWithShock ROS_011_Y_meta destroy with status := .full }

/-- Null checks the targeted instant's printed resource cost when its half resolves. -/
def ROS_023_Y : CardDef :=
  let negate := Effect.ifThen (.stackTargetResourceBelow .arcaneDamageToOpposingHeroes)
    (.prim (.moveCard (.slot 0) .graveyard .top false)) .nop
  { meldWithShock ROS_023_Y_meta negate [{ kind := .stackCard, filter := { types := [.instant] } }]
    with status := .full }

/-- Comet Storm and Shock each deal damage to their own chosen living target. -/
def ROS_024_R : CardDef :=
  { meldWithShock ROS_024_R_meta (arcaneToLiving 5) [{ kind := .livingCard }] with status := .full }

/-- Burn Up watches for one later attack to hit a hero. Shock deals immediate damage. -/
def ROS_012_R : CardDef :=
  let nextHit := Effect.onAttackHitThisTurn { hitsHero := true }
    (.prim (.dealDamage .arcane .defendingHero (.const 4)))
  { meldWithShock ROS_012_R_meta nextHit with status := .full }

/-- Regrowth uses total arcane damage to opposing heroes as a strict base-cost bound. -/
def ROS_253_B : CardDef :=
  let recover := Effect.prim (.recoverGraveyardCard .attackAction false none (some .arcaneDamageToOpposingHeroes))
  { meldWithShock ROS_253_B_meta recover with status := .full }

/-- Earth's Embrace creates a token in its controller's end phase and checks their Earth banishes. -/
def ROS_034_B : CardDef :=
  { WTR.draftCard ROS_034_B_meta [
      .triggered .onStartOfEndPhase false none none {
        body := .seqL [
          .prim (.createToken .controller ELE.ELE_109.id 1),
          .ifThen (.banishedSupertypeThisTurn (.talent .earth)) .nop (.prim (.destroy .self_)) ] }
    ] with status := .full }

/-- Seeds of Tomorrow bottoms an arsenal card as a cost for a five-point damage shield. -/
def ROS_035_B : CardDef :=
  { WTR.draftCard ROS_035_B_meta [] (some {
      extraCosts := [{ cost := .putArsenalCardOnDeckBottom }],
      body := .prim (.preventNextDamage .controller (.const 5) .thisTurn) }) with status := .full }

/-- This attack forbids aura defenders and can destroy one aura controlled by the hit hero. -/
def ROS_216_R : CardDef :=
  { WTR.draftCard ROS_216_R_meta [
      .static_ none .self_ (.forbidDefendingSubtype .aura),
      .triggered .onHitHero false none none {
        body := .destroyPermanentChoice .controller { subtypes := [.aura] } true .nop .nop (some .defendingHero) }]
    with status := .full }

/-- Machinations grants Overpower and live Aura-dependent Go Again to the next Runeblade attack action. -/
def ROS_118_B : CardDef :=
  let attack : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .runeblade] }
  { WTR.draftCard ROS_118_B_meta [] (some {
      body := .seqL [
        .grant (.nextCardPlayed attack) (.grantKeyword .overpower) .thisTurn,
        .grant (.nextCardPlayed attack) (.conditionalKeyword .auraActivityThisTurn .goAgain) .thisTurn ]
    }) with status := .full }

/-- Arcane damage opens instant timing for a one-use Runeblade hit reward. -/
def ROS_119_Y : CardDef :=
  let runeblade : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .runeblade] }
  let discard := Effect.prim (.inspectAndDiscardFromHand .defendingHero .any)
  let card := WTR.draftCard ROS_119_Y_meta [] (some {
    body := .onAttackHitThisTurn { filter := runeblade, hitsHero := true } discard })
  { card with front := { card.front with instantTiming := some .afterArcaneDamage }, status := .full }

/-- A hero's next end phase has two less intellect when this card attacks or defends. -/
def ROS_217_R : CardDef :=
  let effect : EffectDef := { body := .grant (.hero .controller) (.addIntellect (-2)) .nextEndPhase }
  { WTR.draftCard ROS_217_R_meta [
      .triggered .onAttack false none none effect,
      .triggered .onDefend false none none effect] with status := .full }

/-- The winning hero draws and the losing hero discards on this attack's optional wager. -/
def ROS_244_R : CardDef :=
  { HVY.printedWager ROS_244_R_meta .drawAndOtherDiscards with status := .full }

/-- Unsheathed buffs the next sword attack and checks power when its granted trigger resolves. -/
def ROS_248_R : CardDef :=
  let sword := ModScope.nextAttack { CardFilter.weaponAttack with subtypes := [.sword] }
  let goAgain := Effect.ifThen .sourceAttackAboveDoubleBase
    (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) .nop
  { WTR.draftCard ROS_248_R_meta [] (some { body := .seqL [
      .grant sword (.addPower (.const 3)) .thisTurn,
      .grant sword (.grantTrigger .onAttack none goAgain) .thisTurn ] }) with status := .full }

/-- Discard this card to install a two-point shield with a first-prevention reward. -/
def discardPreventionReward (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.discardFromHand {
    body := .prim (.preventNextDamage .controller (.const 2) .thisTurn none (some token)) }]

/-- Haunting Rendition awards one Runechant the first time its shield works. -/
def ROS_120_R : CardDef :=
  { discardPreventionReward ROS_120_R_meta ARC.ARC_112.id with status := .full }

/-- Mental Block awards one Ponder the first time its shield works. -/
def ROS_169_B : CardDef :=
  { discardPreventionReward ROS_169_B_meta DYN.DYN_244.id with status := .full }

/-- On a hero hit, expose one arsenal card before choosing a public card to banish. -/
def exposeThenBanishFromArsenal (base : CardDef) (filter : CardFilter) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none { body := .seqL [
    .prim (.chooseArsenalToTurnFaceUp .defendingHero false),
    .prim (.banishOneArsenal .defendingHero (some filter)) ] }]

/-- Hand Behind the Pen removes one non-attack action card. -/
def ROS_220_R : CardDef := { exposeThenBanishFromArsenal ROS_220_R_meta
    { types := [.action], excludeSubtypes := [.attack] } with status := .full }

/-- Smash Up removes one attack action card. -/
def ROS_221_R : CardDef := { exposeThenBanishFromArsenal ROS_221_R_meta .attackAction with status := .full }

/-- Tongue Tied removes one instant card. -/
def ROS_222_R : CardDef := { exposeThenBanishFromArsenal ROS_222_R_meta
    { types := [.instant] } with status := .full }

/-- Dust from the Fertile Fields is the Ash associated with Ouvia. -/
def ROS_252_R : CardDef :=
  { UPR.ashMaterial ROS_252_R_meta "Ouvia" with status := .full }

/-- Condemn to Slaughter gives the next Runeblade attack a bonus before the aura choices. -/
def condemnToSlaughter (base : CardDef) (bonus : Int) : CardDef :=
  let runeblade : CardFilter := { supertypes := [.class_ .runeblade] }
  let aura : CardFilter := { subtypes := [.aura] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack runeblade) (.addPower (.const bonus)) .thisTurn,
    .destroyPermanentChoice .controller aura true (.opponentsDestroyPermanent aura) .nop ] })

/-- Condemn to Slaughter, red. -/
def ROS_127_R : CardDef := { condemnToSlaughter ROS_127_R_meta 3 with status := .full }

/-- Condemn to Slaughter, yellow. -/
def ROS_128_Y : CardDef := { condemnToSlaughter ROS_128_Y_meta 2 with status := .full }

/-- Condemn to Slaughter, blue. -/
def ROS_129_B : CardDef := { condemnToSlaughter ROS_129_B_meta 1 with status := .full }

/-- Arcane Cussing breaks on damage and leaves Runechants only during its controller's turn. -/
def arcaneCussing (base : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard base [
    .triggered .onControllerDealsOrReceivesDamage false none none { body := .prim (.destroy .self_) },
    .triggered .onLeaveArena false none (some (.and_ .sourceInstalledPermanent (.not_ .opposingTurn))) {
      body := .prim (.createToken .controller ARC.runechantToken.id count) } ]

/-- Arcane Cussing, red. -/
def ROS_152_R : CardDef := { arcaneCussing ROS_152_R_meta 3 with status := .full }

/-- Arcane Cussing, yellow. -/
def ROS_153_Y : CardDef := { arcaneCussing ROS_153_Y_meta 2 with status := .full }

/-- Arcane Cussing, blue. -/
def ROS_154_B : CardDef := { arcaneCussing ROS_154_B_meta 1 with status := .full }

/-- Channel Lightning Valley draws after the controller first damages an opposing hero. -/
def ROS_077_Y : CardDef :=
  { WTR.draftCard ROS_077_Y_meta [
    .triggered .onFirstDamageToOpposingHeroThisTurn false none none { body := .prim (.draw .controller (.const 1)) },
    ELE.channelMaintenance (.talent .lightning) ] with status := .full }

/-- Lightning Greaves gives future instant card plays Go Again for this turn. -/
def ROS_071 : CardDef :=
  { WTR.draftCard ROS_071_meta [.activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {
    body := .grant (.player .controller) (.cardTypePlayGoAgain .instant) .thisTurn }]
    with status := .full }

/-- Flash of Brilliance may discard a Lightning card while resolving its defending trigger. -/
def ROS_072 : CardDef :=
  let lightning : CardFilter := { supertypes := [.talent .lightning] }
  let recover := Effect.prim (.permanentControl (.returnControlledToHand { subtypes := [.aura] }))
  let discard := Effect.discardChosen .controller lightning lightning recover .nop
  { WTR.draftCard ROS_072_meta [
      .triggered .onDefend false none none {
        body := .ifThen (.zoneCountGe .controller .hand lightning 1) (.may discard .nop) .nop }]
    with status := .full }

/-- Twinkle Toes becomes available after a card with the Instant type has been played. -/
def ROS_073 : CardDef :=
  { WTR.draftCard ROS_073_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some (.playedCardTypeThisTurn .instant)) false {
      body := .prim (.preventNextDamage .controller (.const 2) .thisTurn) }] with status := .full }

/-- Current Funnel checks the most recent other action card when its attack trigger resolves. -/
def ROS_074_B : CardDef :=
  { WTR.draftCard ROS_074_B_meta [.triggered .onAttack false none none {
    body := .ifThen (.previousActionCardSupertype (.talent .lightning)) (.seqL [
      .grant .self_ (.grantKeyword .goAgain) .thisChainLink,
      .grant (.player .controller) .nextActionGoAgain .thisTurn ]) .nop }] with status := .full }

/-- Bloodtorn Bodice sacrifices itself and a controlled Aura for a resource. -/
def ROS_115 : CardDef :=
  { WTR.draftCard ROS_115_meta [
    .activated .action false {} [{ cost := .destroySelf }, { cost := .destroyPermanent { subtypes := [.aura] } 1 }]
      none true { body := .prim (.gainResource .controller (.const 1)) } ] with status := .full }

/-- Splatter Skull claims one card hidden by Intimidate when it hits a hero. -/
def ROS_243_R : CardDef :=
  { WTR.draftCard ROS_243_R_meta [
      .triggered .onHitHero false none none {
        body := .prim (.banishedCardEffect (.moveIntimidatedToGraveyard .defendingHero)) }]
    with status := .full }

/-- Staff of Verdant Shoots amps and rewards an Earth pitch made for its activation. -/
def ROS_015 : CardDef :=
  let earth : CardFilter := { supertypes := [.talent .earth] }
  { WTR.draftCard ROS_015_meta [
      .activated .action true { resources := 3 } [] none true {
        body := .prim (.amp .controller 1) },
      .triggered (.onSelfActivateAbilityMatchingPitch 0 earth) false none none {
        body := .onNextArcaneDamageCreate ELE.ELE_109.id } ]
    with status := .full }

/-- Volzar locks in Amp when its ability resolves, using this turn's Lightning card plays. -/
def ROS_021 : CardDef :=
  let sigil : CardFilter := { subtypes := [.aura], nameContains := some "Sigil" }
  { WTR.draftCard ROS_021_meta [
      .activated .instant true { resources := 1 } [] none false {
        activationDiscountForPermanent := some (sigil, 1)
        body := .prim (.ampAmount .controller (.cardsPlayedWithSupertypeThisTurn (.talent .lightning))) } ]
    with status := .full }

/-- Eclectic Magnetism can let a non-attack action use instant timing during its attack's link. -/
def ROS_075_R : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { WTR.draftCard ROS_075_R_meta [.triggered .onAttack false none none {
      body := .may (.grant (.player .controller) (.nextCardAsInstant nonAttack) .thisChainLink) .nop }]
    with status := .full }

/-- Arc Lightning observes every Go Again resolution this turn, including its own. -/
def ROS_010_Y : CardDef :=
  { WTR.draftCard ROS_010_Y_meta [] (some {
      body := .seqL [
        .onGoAgainThisTurn (arcaneToLiving 1) { kind := .livingCard },
        .grant (.nextCardPlayed { types := [.action] }) (.grantKeyword .goAgain) .thisTurn ] })
    with status := .full }

/-- Plan for the Worst inspects the target and schedules their next end-phase loss. -/
def ROS_247_B : CardDef :=
  let target := PlayerRef.ownerOfSlot 0
  let traps : CardFilter := { subtypes := [.trap] }
  let remove := Effect.seqL [.prim (.discardHand target), .prim (.destroyArsenal target)]
  { WTR.draftCard ROS_247_B_meta [] (some {
      targets := [{ kind := .hero }]
      body := .seqL [
        .may (.prim (.lookAtHand target true)) .nop,
        .onPlayerEndPhase target remove,
        .prim (.searchDeck .controller traps (some 3) .hand true none (shuffleAfter := false)),
        .prim (.putHandOnTop .controller (.const 2)),
        .prim (.shuffleZone .controller .deck) ] })
    with status := .full }

/-- Truce watches the chosen opponent's end phase and attacks against its controller's side. -/
def ROS_219_B : CardDef :=
  let destroy := Effect.prim (.destroy .self_)
  let endPhase := Effect.seqL [
    destroy, .prim (.gainLife .controller (.const 3)), .prim (.gainLife (.ownerOfSlot 0) (.const 3)) ]
  let targeted := Effect.seqL [destroy, .prim (.draw .controller (.const 1))]
  { WTR.draftCard ROS_219_B_meta [
      .triggered .onEnterArena false none none { body := .chooseArenaOpponent endPhase targeted } ]
    with status := .full }

/-- Behavior overrides for the generated ROS metadata. -/
def overrides : List CardDef := [
  ROS_219_B,
  ROS_247_B,
  ROS_010_Y, ROS_011_Y, ROS_023_Y,
  ROS_075_R,
  ROS_015, ROS_021,
  ROS_115,
  ROS_071, ROS_072, ROS_073, ROS_074_B, ROS_243_R,
  ROS_077_Y,
  ROS_127_R, ROS_128_Y, ROS_129_B, ROS_152_R, ROS_153_Y, ROS_154_B,
  ROS_252_R,
  ROS_120_R, ROS_169_B, ROS_220_R, ROS_221_R, ROS_222_R,
  ROS_248_R,
  ROS_118_B, ROS_119_Y, ROS_217_R, ROS_244_R,
  ROS_034_B, ROS_035_B, ROS_216_R,
  ROS_012_R, ROS_013, ROS_014, ROS_253_B,
  ROS_017_Y, ROS_018_R,
  ROS_001, ROS_002, ROS_004_B, ROS_033_R, ROS_130_R, ROS_131_Y, ROS_132_B,
  ROS_101_R, ROS_102_Y, ROS_103_B,
  ROS_166_B, ROS_167_R, ROS_168_B, ROS_170_R, ROS_171_Y, ROS_172_B,
  ROS_027, ROS_028, ROS_029, ROS_030, ROS_058_R, ROS_059_Y, ROS_060_B, ROS_179_R, ROS_180_Y, ROS_181_B,
  ROS_007, ROS_019, ROS_020, ROS_155_R, ROS_156_Y, ROS_157_B, ROS_164, ROS_218_B, ROS_249, ROS_251,
  ROS_189_R, ROS_190_Y, ROS_191_B,
  ROS_195_R, ROS_196_Y, ROS_197_B, ROS_198_R, ROS_199_Y, ROS_200_B, ROS_201_R, ROS_202_Y, ROS_203_B,
  ROS_031_R, ROS_032_Y, ROS_042_R, ROS_043_Y, ROS_044_B, ROS_049_R, ROS_050_Y, ROS_051_B, ROS_052_R, ROS_053_Y, ROS_054_B,
  ROS_231_R, ROS_232_Y, ROS_233_B,
  ROS_211, ROS_212, ROS_213, ROS_214,
  ROS_133_B, ROS_182_B, ROS_230_B,
  ROS_173_R, ROS_174_Y, ROS_175_B, ROS_176_R, ROS_177_Y, ROS_178_B,
  ROS_000_B,
  ROS_114,
  ROS_064_R, ROS_065_Y, ROS_066_B,
  ROS_207_R, ROS_208_Y, ROS_209_B,
  ROS_134_R, ROS_135_Y, ROS_136_B,
  ROS_223_R, ROS_224_Y, ROS_225_B,
  ROS_089_R, ROS_090_Y, ROS_091_B,
  ROS_022_Y, ROS_024_R, ROS_070_B, ROS_161_B, ROS_163, ROS_226_B,
  ROS_003, ROS_124_R, ROS_125_Y, ROS_126_B, ROS_140_R, ROS_141_Y,
  ROS_142_B, ROS_149_R, ROS_150_Y, ROS_151_B,
  ROS_117_R, ROS_121_R, ROS_122_Y, ROS_123_B,
  ROS_076_R, ROS_078_B, ROS_079_R, ROS_080_Y, ROS_081_B, ROS_165, ROS_192_R, ROS_193_Y,
  ROS_194_B, ROS_186_R, ROS_187_Y, ROS_188_B,
  ROS_204_R, ROS_205_Y, ROS_206_B,
    ROS_055_R, ROS_056_Y, ROS_057_B, ROS_104_R, ROS_105_Y, ROS_106_B,
  ROS_113_B, ROS_210_B, ROS_005_Y, ROS_006_R, ROS_016_B, ROS_036_R, ROS_037_Y, ROS_038_B, ROS_045_B, ROS_082_R, ROS_083_Y,
  ROS_039_R, ROS_040_Y, ROS_041_B,
  ROS_084_B, ROS_085_R, ROS_086_Y, ROS_087_B, ROS_088_B, ROS_061_R, ROS_062_Y, ROS_063_B, ROS_067_R, ROS_068_Y,
  ROS_069_B, ROS_094_B, ROS_110_R, ROS_111_Y, ROS_112_B, ROS_116,
  ROS_143_R, ROS_144_Y, ROS_145_B, ROS_239, ROS_240, ROS_241,
  ROS_242, ROS_245_R, ROS_246, ROS_250]

/-- Logical cards first printed in Rosetta and its launch decks. -/
def rosCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ROS

end
