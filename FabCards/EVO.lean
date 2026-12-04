module

public import FabCards.EVO.Meta
public import FabCards.TCC
public import FabCards.WTR
public import FabCards.UPR
public import FabCards.ARC
public import FabCards.DTD
public import FabCards.DYN
public import FabCards.CRU

@[expose] public section

namespace FabCards.EVO

open Fab FabCards.EVO.Meta

/-- Teklo Base Head uses Blade Break. -/
def EVO_018 : CardDef := { EVO_018_meta with status := .full }

/-- Teklo Base Chest uses Blade Break. -/
def EVO_019 : CardDef := { EVO_019_meta with status := .full }

/-- Teklo Base Arms uses Blade Break. -/
def EVO_020 : CardDef := { EVO_020_meta with status := .full }

/-- Teklo Base Legs uses Blade Break. -/
def EVO_021 : CardDef := { EVO_021_meta with status := .full }

/-- Offer Galvanize when the card defends. -/
def galvanizeBlock (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .prim (.galvanize (.defense 2)) }]

/-- Cognition Field, red. -/
def EVO_117_R : CardDef := { galvanizeBlock EVO_117_R_meta with status := .full }

/-- Cognition Field, yellow. -/
def EVO_118_Y : CardDef := { galvanizeBlock EVO_118_Y_meta with status := .full }

/-- Cognition Field, blue. -/
def EVO_119_B : CardDef := { galvanizeBlock EVO_119_B_meta with status := .full }

/-- Infuse Alloy, red. -/
def EVO_120_R : CardDef := { galvanizeBlock EVO_120_R_meta with status := .full }

/-- Infuse Alloy, yellow. -/
def EVO_121_Y : CardDef := { galvanizeBlock EVO_121_Y_meta with status := .full }

/-- Infuse Alloy, blue. -/
def EVO_122_B : CardDef := { galvanizeBlock EVO_122_B_meta with status := .full }

/-- Infuse Titanium, red. -/
def EVO_123_R : CardDef := { galvanizeBlock EVO_123_R_meta with status := .full }

/-- Infuse Titanium, yellow. -/
def EVO_124_Y : CardDef := { galvanizeBlock EVO_124_Y_meta with status := .full }

/-- Infuse Titanium, blue. -/
def EVO_125_B : CardDef := { galvanizeBlock EVO_125_B_meta with status := .full }

/-- Increase the next Mechanologist attack's power by the printed amount. -/
def gigawatt (base : CardDef) (bonus : Nat) : CardDef :=
  let filter : CardFilter := { supertypes := [.class_ .mechanologist] }
  WTR.draftCard base [] (some { body := .grant (.nextAttack filter) (.addPower (.const bonus)) .thisTurn })

/-- Gigawatt, red. -/
def EVO_156_R : CardDef := { gigawatt EVO_156_R_meta 4 with status := .full }

/-- Gigawatt, yellow. -/
def EVO_157_Y : CardDef := { gigawatt EVO_157_Y_meta 3 with status := .full }

/-- Gigawatt, blue. -/
def EVO_158_B : CardDef := { gigawatt EVO_158_B_meta 2 with status := .full }

/-- Zero to Fifty, red, uses Boost. -/
def EVO_162_R : CardDef := { EVO_162_R_meta with status := .full }

/-- Zero to Fifty, yellow, uses Boost. -/
def EVO_163_Y : CardDef := { EVO_163_Y_meta with status := .full }

/-- Zero to Fifty, blue, uses Boost. -/
def EVO_164_B : CardDef := { EVO_164_B_meta with status := .full }

/-- Razzle Dazzle, red, uses Boost. -/
def EVO_165_R : CardDef := { EVO_165_R_meta with status := .full }

/-- Razzle Dazzle, yellow, uses Boost. -/
def EVO_166_Y : CardDef := { EVO_166_Y_meta with status := .full }

/-- Razzle Dazzle, blue, uses Boost. -/
def EVO_167_B : CardDef := { EVO_167_B_meta with status := .full }

/-- Full Tilt, red, uses Boost. -/
def EVO_168_R : CardDef := { EVO_168_R_meta with status := .full }

/-- Full Tilt, yellow, uses Boost. -/
def EVO_169_Y : CardDef := { EVO_169_Y_meta with status := .full }

/-- Full Tilt, blue, uses Boost. -/
def EVO_170_B : CardDef := { EVO_170_B_meta with status := .full }

/-- Gas Guzzler, red, uses Boost. -/
def EVO_171_R : CardDef := { EVO_171_R_meta with status := .full }

/-- Gas Guzzler, yellow, uses Boost. -/
def EVO_172_Y : CardDef := { EVO_172_Y_meta with status := .full }

/-- Gas Guzzler, blue, uses Boost. -/
def EVO_173_B : CardDef := { EVO_173_B_meta with status := .full }

/-- Opt once when the Boost attack hits. -/
def optOnHit (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none { body := .prim (.opt .controller 1) }]

/-- Data Link, red. -/
def EVO_186_R : CardDef := { optOnHit EVO_186_R_meta with status := .full }

/-- Data Link, yellow. -/
def EVO_187_Y : CardDef := { optOnHit EVO_187_Y_meta with status := .full }

/-- Data Link, blue. -/
def EVO_188_B : CardDef := { optOnHit EVO_188_B_meta with status := .full }

/-- Dive Through Data, red. -/
def EVO_189_R : CardDef := { optOnHit EVO_189_R_meta with status := .full }

/-- Dive Through Data, yellow. -/
def EVO_190_Y : CardDef := { optOnHit EVO_190_Y_meta with status := .full }

/-- Dive Through Data, blue. -/
def EVO_191_B : CardDef := { optOnHit EVO_191_B_meta with status := .full }

/-- On a hit, offer to deploy an eligible item from the controller's hand. -/
def deployOnHit (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
    body := .prim (.putHandPermanent .controller { subtypes := [.item], maxCost := some 1 }) }]

/-- Expedite, red. -/
def EVO_198_R : CardDef := { deployOnHit EVO_198_R_meta with status := .full }

/-- Expedite, yellow. -/
def EVO_199_Y : CardDef := { deployOnHit EVO_199_Y_meta with status := .full }

/-- Expedite, blue. -/
def EVO_200_B : CardDef := { deployOnHit EVO_200_B_meta with status := .full }

/-- MetEx, red. -/
def EVO_201_R : CardDef := { deployOnHit EVO_201_R_meta with status := .full }

/-- MetEx, yellow. -/
def EVO_202_Y : CardDef := { deployOnHit EVO_202_Y_meta with status := .full }

/-- MetEx, blue. -/
def EVO_203_B : CardDef := { deployOnHit EVO_203_B_meta with status := .full }

/-- Under Loop, yellow. -/
def EVO_217_Y : CardDef := { ARC.overLoop EVO_217_Y_meta with status := .full }

/-- Under Loop, blue. -/
def EVO_218_B : CardDef := { ARC.overLoop EVO_218_B_meta with status := .full }

/-- The hero hit by Intoxicating Shot creates both tokens. -/
def EVO_241_B : CardDef := { WTR.draftCard EVO_241_B_meta [.triggered .onHitHero false none none {
    body := .seqL [
      .prim (.createToken .defendingHero DTD.DTD_232.id 1),
      .prim (.createToken .defendingHero WTR.WTR_225.id 1) ] }] with status := .full }

/-- Boost history gives Burn Rubber both a power bonus and an equipment restriction. -/
def EVO_154_R : CardDef :=
  let boosted := some (Condition.boostedThisTurn 2)
  { WTR.draftCard EVO_154_R_meta [
      .static_ boosted .self_ (.addPower (.const 2)),
      .static_ boosted .self_ .forbidEquipmentDefenseOnAttack ] with status := .full }

/-- Gear used to pay Boost makes the attack stronger. -/
def boostWithGear (base : CardDef) (bonus : Nat) : CardDef :=
  let condition := Condition.boostBanishedMatches [{ subtypes := [.item] }, { types := [.equipment] }]
  WTR.draftCard base [.static_ (some condition) .self_ (.addPower (.const bonus))]

/-- Attack that cannot be defended by equipment even when the player declines Boost. -/
def bypassArmor (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .forbidEquipmentDefenseOnAttack]

/-- Sprocket Rocket, red. -/
def EVO_192_R : CardDef := { boostWithGear EVO_192_R_meta 1 with status := .full }

/-- Sprocket Rocket, yellow. -/
def EVO_193_Y : CardDef := { boostWithGear EVO_193_Y_meta 1 with status := .full }

/-- Sprocket Rocket, blue. -/
def EVO_194_B : CardDef := { boostWithGear EVO_194_B_meta 1 with status := .full }

/-- Dumpster Dive, red. -/
def EVO_195_R : CardDef := { boostWithGear EVO_195_R_meta 1 with status := .full }

/-- Dumpster Dive, yellow. -/
def EVO_196_Y : CardDef := { boostWithGear EVO_196_Y_meta 1 with status := .full }

/-- Dumpster Dive, blue. -/
def EVO_197_B : CardDef := { boostWithGear EVO_197_B_meta 1 with status := .full }

/-- Out Pace, red. -/
def EVO_204_R : CardDef := { bypassArmor EVO_204_R_meta with status := .full }

/-- Out Pace, yellow. -/
def EVO_205_Y : CardDef := { bypassArmor EVO_205_Y_meta with status := .full }

/-- Out Pace, blue. -/
def EVO_206_B : CardDef := { bypassArmor EVO_206_B_meta with status := .full }

/-- Lay Waste, red. -/
def EVO_207_R : CardDef := { bypassArmor EVO_207_R_meta with status := .full }

/-- Lay Waste, yellow. -/
def EVO_208_Y : CardDef := { bypassArmor EVO_208_Y_meta with status := .full }

/-- Lay Waste, blue. -/
def EVO_209_B : CardDef := { bypassArmor EVO_209_B_meta with status := .full }

/-- This attack gains Overpower while its controller has a Hyper Driver. -/
def driverOverpower (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some DYN.controlsHyperDriver) .self_ (.grantKeyword .overpower)]

/-- Bull Bar, red. -/
def EVO_147_R : CardDef := { driverOverpower EVO_147_R_meta with status := .full }

/-- Bull Bar, yellow. -/
def EVO_148_Y : CardDef := { driverOverpower EVO_148_Y_meta with status := .full }

/-- Bull Bar, blue. -/
def EVO_149_B : CardDef := { driverOverpower EVO_149_B_meta with status := .full }

/-- Rev Up, red. -/
def EVO_183_R : CardDef := { DYN.controlledDriverDiscount EVO_183_R_meta with status := .full }

/-- Rev Up, yellow. -/
def EVO_184_Y : CardDef := { DYN.controlledDriverDiscount EVO_184_Y_meta with status := .full }

/-- Rev Up, blue. -/
def EVO_185_B : CardDef := { DYN.controlledDriverDiscount EVO_185_B_meta with status := .full }

/-- Big Bertha, red. -/
def EVO_177_R : CardDef := { DYN.boostBanishedLoadDriver EVO_177_R_meta with status := .full }
/-- Big Bertha, yellow. -/
def EVO_178_Y : CardDef := { DYN.boostBanishedLoadDriver EVO_178_Y_meta with status := .full }
/-- Big Bertha, blue. -/
def EVO_179_B : CardDef := { DYN.boostBanishedLoadDriver EVO_179_B_meta with status := .full }

/-- This Block gains two defense against an attack with Overpower. -/
def tekloneticForceField (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered (.onDefendAttack (.attackKeyword .overpower)) false none none {
    body := .grant .self_ (.addDefense (.const 2)) .thisChainLink }]

/-- Teklonetic Force Field, red. -/
def EVO_231_R : CardDef :=
  { tekloneticForceField EVO_231_R_meta with status := .full }

/-- Teklonetic Force Field, yellow. -/
def EVO_232_Y : CardDef :=
  { tekloneticForceField EVO_232_Y_meta with status := .full }

/-- Teklonetic Force Field, blue. -/
def EVO_233_B : CardDef :=
  { tekloneticForceField EVO_233_B_meta with status := .full }

/-- Twin Drive offers both printed Boost costs independently. -/
def EVO_142_R : CardDef :=
  { EVO_142_R_meta with front := { EVO_142_R_meta.front with
      keywords := .boost :: EVO_142_R_meta.front.keywords }, status := .full }

/-- Liquid-Cooled Mayhem, yellow. -/
def EVO_065_Y : CardDef := { TCC.liquidCooledMayhem EVO_065_Y_meta with status := .full }

/-- Quickfire discounts for all printings of Hyper Driver and rewards the next paid Boost attack. -/
def quickfire (base : CardDef) (power : Int) : CardDef :=
  let drivers : CardFilter := { nameIn := ["Hyper Driver"], subtypes := [.item] }
  WTR.draftCard base [.static_ none .self_ (.modifyPlayCostPerMatchingPermanent drivers (-1))] (some {
    body := .grant (.nextAttackWithCost .boost) (.addPower (.const power)) .thisTurn })

/-- Quickfire, red. -/
def EVO_225_R : CardDef := { quickfire EVO_225_R_meta 4 with status := .full }

/-- Quickfire, yellow. -/
def EVO_226_Y : CardDef := { quickfire EVO_226_Y_meta 3 with status := .full }

/-- Quickfire, blue. -/
def EVO_227_B : CardDef := { quickfire EVO_227_B_meta 2 with status := .full }

/-- Galvanize an item on defense. On attack, apply this modifier after a controlled item is destroyed. -/
def itemDestructionAttack (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [
    .triggered .onDefend false none none { body := .prim (.galvanize (.defense 2)) },
    .static_ (some .itemDestroyedThisTurn) .self_ modifier ]

/-- Action cards defending Ratchet Up lose one defense after its controller's item is destroyed. -/
def ratchet : ContinuousMod := .modifyMatchingDefendersDefense { types := [.action] } (-1)

/-- Ratchet Up, red. -/
def EVO_105_R : CardDef :=
  { itemDestructionAttack EVO_105_R_meta ratchet with status := .full }

/-- Ratchet Up, yellow. -/
def EVO_106_Y : CardDef :=
  { itemDestructionAttack EVO_106_Y_meta ratchet with status := .full }

/-- Ratchet Up, blue. -/
def EVO_107_B : CardDef :=
  { itemDestructionAttack EVO_107_B_meta ratchet with status := .full }

/-- Soup Up, red. -/
def EVO_111_R : CardDef :=
  { itemDestructionAttack EVO_111_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Soup Up, yellow. -/
def EVO_112_Y : CardDef :=
  { itemDestructionAttack EVO_112_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Soup Up, blue. -/
def EVO_113_B : CardDef :=
  { itemDestructionAttack EVO_113_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Torque Tuned, red. -/
def EVO_114_R : CardDef :=
  { itemDestructionAttack EVO_114_R_meta (.grantKeyword .overpower) with status := .full }

/-- Torque Tuned, yellow. -/
def EVO_115_Y : CardDef :=
  { itemDestructionAttack EVO_115_Y_meta (.grantKeyword .overpower) with status := .full }

/-- Torque Tuned, blue. -/
def EVO_116_B : CardDef :=
  { itemDestructionAttack EVO_116_B_meta (.grantKeyword .overpower) with status := .full }

/-- Steel Street Hoons, blue. -/
def EVO_141_B : CardDef :=
  { itemDestructionAttack EVO_141_B_meta (.addPower (.const 2)) with status := .full }

/-- Gas Up can recover one face-up Hyper Driver after scheduling a paid-Boost reward. -/
def gasUp (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some { body := .seqL [
    .grant (.nextAttackWithCost .boost) (.addPower (.const amount)) .thisTurn,
    .prim (.putBanishedPermanent .controller { nameIn := ["Hyper Driver"], subtypes := [.item] }) ] })

/-- Re-Charge! can add steam to a Hyper Driver in the arena or on the stack. -/
def reCharge (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some { body := .seqL [
    .prim (.addCounterToControlledPermanent { nameIn := ["Hyper Driver"], subtypes := [.item] } .steam 1 true),
    .grant (.nextAttackWithCost .boost) (.addPower (.const amount)) .thisTurn ] })

/-- Gas Up, red. -/
def EVO_222_R : CardDef := { gasUp EVO_222_R_meta 4 with status := .full }

/-- Gas Up, yellow. -/
def EVO_223_Y : CardDef := { gasUp EVO_223_Y_meta 3 with status := .full }

/-- Gas Up, blue. -/
def EVO_224_B : CardDef := { gasUp EVO_224_B_meta 2 with status := .full }

/-- Re-Charge!, red. -/
def EVO_228_R : CardDef := { reCharge EVO_228_R_meta 4 with status := .full }

/-- Re-Charge!, yellow. -/
def EVO_229_Y : CardDef := { reCharge EVO_229_Y_meta 3 with status := .full }

/-- Re-Charge!, blue. -/
def EVO_230_B : CardDef := { reCharge EVO_230_B_meta 2 with status := .full }

/-- Big Shot counts paid Boost costs this turn. -/
def EVO_153_R : CardDef :=
  { WTR.draftCard EVO_153_R_meta
      [.static_ (some (.boostedThisTurn 2)) .self_ (.addPower (.const 2))] with status := .full }

/-- Tectonic Rift creates one Seismic Surge for each resource declared as X. -/
def EVO_238_B : CardDef :=
  { WTR.draftCard EVO_238_B_meta [] (some {
      body := .prim (.createTokenAmount .controller WTR.WTR_075.id .xValue) }) with status := .full }

/-- Mechanical Strength, first printed in Bright Lights in yellow. -/
def EVO_068_Y : CardDef := { TCC.mechanicalStrength EVO_068_Y_meta with status := .full }

/-- Steel Street Enforcement gains one defense per equipped Evo while defending. -/
def EVO_060_B : CardDef :=
  { WTR.draftCard EVO_060_B_meta [
    .static_ (some .sourceDefending) .self_ (.addDefense (.equippedCount .controller TCC.equippedEvo))]
    with status := .full }

/-- Heavy Artillery prevents attack actions below its attacker's equipped Evo count from defending. -/
def heavyArtillery (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.minimumAttackDefenderCostByEquipped TCC.equippedEvo)]

/-- Heavy Artillery, red. -/
def EVO_061_R : CardDef := { heavyArtillery EVO_061_R_meta with status := .full }

/-- Heavy Artillery, yellow. -/
def EVO_062_Y : CardDef := { heavyArtillery EVO_062_Y_meta with status := .full }

/-- Heavy Artillery, blue. -/
def EVO_063_B : CardDef := { heavyArtillery EVO_063_B_meta with status := .full }

/-- Add one power for each equipment on this attack's link. -/
def powerPerEquipmentDefender (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.addPowerPerEquipmentDefender 1)]

/-- Fender Bender, red. -/
def EVO_210_R : CardDef := { powerPerEquipmentDefender EVO_210_R_meta with status := .full }

/-- Fender Bender, yellow. -/
def EVO_211_Y : CardDef := { powerPerEquipmentDefender EVO_211_Y_meta with status := .full }

/-- Fender Bender, blue. -/
def EVO_212_B : CardDef := { powerPerEquipmentDefender EVO_212_B_meta with status := .full }

/-- Panel Beater, red. -/
def EVO_213_R : CardDef := { powerPerEquipmentDefender EVO_213_R_meta with status := .full }

/-- Panel Beater, yellow. -/
def EVO_214_Y : CardDef := { powerPerEquipmentDefender EVO_214_Y_meta with status := .full }

/-- Panel Beater, blue. -/
def EVO_215_B : CardDef := { powerPerEquipmentDefender EVO_215_B_meta with status := .full }

/-- Scrap Trader may pay both printed Scrap costs, then gains resources for each card scrapped. -/
def EVO_101_R : CardDef :=
  let base := { EVO_101_R_meta with front := { EVO_101_R_meta.front with keywords := [.scrap, .scrap] } }
  { WTR.draftCard base [] (some { body := .prim (.gainResource .controller (.scrapCountTimes 2)) })
    with status := .full }

/-- Run the attack effect only when this play scrapped a card. -/
def scrapAttack (base : CardDef) (body : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none (some .scrappedForPlay) { body }]

/-- Give the next Evo permission to be played at instant speed. -/
def scrapCompactor (base : CardDef) : CardDef :=
  scrapAttack base (.grant (.player .controller)
    (.nextCardAsInstant { subtypes := [.evo] }) .thisTurn)

/-- Choose a controlled Item with Crank and add a steam counter. -/
def scrapHarvester (base : CardDef) : CardDef :=
  let item : CardFilter := { subtypes := [.item], keywords := [.crank] }
  scrapAttack base (.prim (.addCounterToControlledPermanent item .steam 1 true))

/-- Hydraulic Press, red. -/
def EVO_102_R : CardDef := { scrapAttack EVO_102_R_meta (.grant .self_ (.grantKeyword .overpower) .thisChainLink) with status := .full }

/-- Hydraulic Press, yellow. -/
def EVO_103_Y : CardDef := { scrapAttack EVO_103_Y_meta (.grant .self_ (.grantKeyword .overpower) .thisChainLink) with status := .full }

/-- Hydraulic Press, blue. -/
def EVO_104_B : CardDef := { scrapAttack EVO_104_B_meta (.grant .self_ (.grantKeyword .overpower) .thisChainLink) with status := .full }

/-- Scrap Hopper, red. -/
def EVO_108_R : CardDef := { scrapAttack EVO_108_R_meta (.prim (.createToken .controller WTR.WTR_225.id 1)) with status := .full }

/-- Scrap Hopper, yellow. -/
def EVO_109_Y : CardDef := { scrapAttack EVO_109_Y_meta (.prim (.createToken .controller WTR.WTR_225.id 1)) with status := .full }

/-- Scrap Hopper, blue. -/
def EVO_110_B : CardDef := { scrapAttack EVO_110_B_meta (.prim (.createToken .controller WTR.WTR_225.id 1)) with status := .full }

/-- Junkyard Dogg, red. -/
def EVO_126_R : CardDef := { scrapAttack EVO_126_R_meta (.grant .self_ (.addPower (.const 1)) .thisChainLink) with status := .full }

/-- Junkyard Dogg, yellow. -/
def EVO_127_Y : CardDef := { scrapAttack EVO_127_Y_meta (.grant .self_ (.addPower (.const 1)) .thisChainLink) with status := .full }

/-- Junkyard Dogg, blue. -/
def EVO_128_B : CardDef := { scrapAttack EVO_128_B_meta (.grant .self_ (.addPower (.const 1)) .thisChainLink) with status := .full }

/-- Scrap Compactor, red. -/
def EVO_129_R : CardDef := { scrapCompactor EVO_129_R_meta with status := .full }

/-- Scrap Compactor, yellow. -/
def EVO_130_Y : CardDef := { scrapCompactor EVO_130_Y_meta with status := .full }

/-- Scrap Compactor, blue. -/
def EVO_131_B : CardDef := { scrapCompactor EVO_131_B_meta with status := .full }

/-- Scrap Harvester, red. -/
def EVO_132_R : CardDef := { scrapHarvester EVO_132_R_meta with status := .full }

/-- Scrap Harvester, yellow. -/
def EVO_133_Y : CardDef := { scrapHarvester EVO_133_Y_meta with status := .full }

/-- Scrap Harvester, blue. -/
def EVO_134_B : CardDef := { scrapHarvester EVO_134_B_meta with status := .full }

/-- Scrap Prospector, red. -/
def EVO_135_R : CardDef := { scrapAttack EVO_135_R_meta (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Scrap Prospector, yellow. -/
def EVO_136_Y : CardDef := { scrapAttack EVO_136_Y_meta (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Scrap Prospector, blue. -/
def EVO_137_B : CardDef := { scrapAttack EVO_137_B_meta (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- System Failure checks the actual steam counters on its declared target. -/
def EVO_144_Y : CardDef :=
  { WTR.draftCard EVO_144_Y_meta [] (some {
      targets := [{ kind := .equipmentItemOrWeapon }]
      body := .prim (.removeSteamCountersAndDamage (.slot 0)) }) with status := .full }

/-- Spring a Leak chooses a card controlled by the hit hero at resolution. -/
def springALeak (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .prim (.chooseSteamCounterRemoval .defendingHero) }]

/-- Spring a Leak, red. -/
def EVO_150_R : CardDef := { springALeak EVO_150_R_meta with status := .full }

/-- Spring a Leak, yellow. -/
def EVO_151_Y : CardDef := { springALeak EVO_151_Y_meta with status := .full }

/-- Spring a Leak, blue. -/
def EVO_152_B : CardDef := { springALeak EVO_152_B_meta with status := .full }

/-- Wax Off checks that its own controller played a card named Wax On this turn. -/
def EVO_239_B : CardDef :=
  { WTR.draftCard EVO_239_B_meta [] (some {
      body := .ifThen (.cardNamedPlayedThisTurn "Wax On")
        (.prim (.createToken .controller CRU.CRU_075.id 1)) .nop }) with status := .full }

/-- Sonata Fantasmia creates X Runechants and discards three random cards only at X ≥ 6. -/
def EVO_242_B : CardDef :=
  let target := PlayerRef.ownerOfSlot 0
  { WTR.draftCard EVO_242_B_meta [] (some {
      targets := [{ kind := .hero }]
      body := .seqL [
        .prim (.createTokenAmount .controller ARC.ARC_112.id .xValue),
        .ifThen (.xValueAtLeast 6)
          (.ifThen (.heroInGame target) (.prim (.discardRandom target (.const 3))) .nop) .nop ] })
    with status := .full }

/-- Slay can destroy a face-up Angel Ally, including an Angel token. -/
def EVO_248_R : CardDef :=
  { WTR.draftCard EVO_248_R_meta [] (some {
      targets := [{ kind := .anyPermanent, filter := { subtypes := [.angel, .ally] } }]
      body := .prim (.destroy (.slot 0)) }) with status := .full }

/-- Activate a reusable Item by moving it to the bottom of its owner's deck. -/
def bottomDeckItem (base : CardDef) (speed : ActivationSpeed) (body : Effect) : CardDef :=
  WTR.draftCard base [.activated speed false {} [{ cost := .putSelfOnDeckBottom }] none false { body }]

/-- Fuel Injector converts the installed Item into a single resource at instant speed. -/
def EVO_075_B : CardDef :=
  { bottomDeckItem EVO_075_B_meta .instant (.prim (.gainResource .controller (.const 1)))
    with status := .full }

/-- Medkit spends an action and the installed Item to gain 2 life. -/
def EVO_076_B : CardDef :=
  { bottomDeckItem EVO_076_B_meta .action (.prim (.gainLife .controller (.const 2)))
    with status := .full }

/-- Steam Canister moves to deck bottom and places a counter on a controlled Crank Item. -/
def EVO_077_B : CardDef :=
  let item : CardFilter := { subtypes := [.item], keywords := [.crank] }
  { bottomDeckItem EVO_077_B_meta .instant (.prim (.addCounterToControlledPermanent item .steam 1 true))
    with status := .full }

/-- Phantasmal Tidemaw grows each time a controlled Illusionist card is destroyed. -/
def EVO_244_B : CardDef :=
  let illusionist : CardFilter := { supertypes := [.class_ .illusionist] }
  { WTR.draftCard EVO_244_B_meta [.triggered (.onControlledDestroyed [illusionist]) false none none {
      body := .prim (.addCounter .self_ .plusOnePower (.const 1)) }] with status := .full }

/-- Items with Crank can spend a steam counter when entering and again at each upkeep. -/
def crankItem (base : CardDef) (steam : Nat) (abilities : List Ability) : CardDef :=
  let upkeep : Effect := .ifThen (.sourceInArena none) (.ifThen (.sourceCounterLt .steam 1)
    (.prim (.destroy .self_)) (.chooseOne (EffectList.ofList [
      .prim (.removeCounter .self_ .steam (.const 1)), .prim (.destroy .self_)]))) .nop
  let counted := { base with front := { base.front with entryCounters := [(.steam, steam)] } }
  WTR.draftCard counted (.triggered .onStartOfTurn false none none { body := upkeep } :: abilities)

/-- Grinding Gears can remove the top card of its declared hero's deck. -/
def EVO_070_B : CardDef :=
  { crankItem EVO_070_B_meta 1 [.activated .action false {} [] none false {
      targets := [{ kind := .hero }]
      body := .destroyDeckTop (.ownerOfSlot 0) .any .nop }] with status := .full }

/-- Quantum Processor puts a qualifying Mechanologist item from hand into the arena. -/
def EVO_072_Y : CardDef :=
  let filter : CardFilter := { subtypes := [.item], supertypes := [.class_ .mechanologist], maxCost := some 1 }
  { crankItem EVO_072_Y_meta 1 [.activated .instant true {} [] none false {
      body := .prim (.putHandPermanent .controller filter) }] with status := .full }

/-- Backup Protocol recovers a Mechanologist attack action card of the specified color. -/
def backupProtocol (base : CardDef) (color : ColorStrip) : CardDef :=
  let filter := { CardFilter.attackAction with supertypes := [.class_ .mechanologist], color := some color }
  crankItem base 1 [.activated .instant false { resources := 2 } [{ cost := .destroySelf }] none false {
    body := .prim (.recoverGraveyardCard filter false) }]

/-- Backup Protocol: RED. -/
def EVO_081_R : CardDef := { backupProtocol EVO_081_R_meta .red with status := .full }

/-- Backup Protocol: YEL. -/
def EVO_082_Y : CardDef := { backupProtocol EVO_082_Y_meta .yellow with status := .full }

/-- Backup Protocol: BLU. -/
def EVO_083_B : CardDef := { backupProtocol EVO_083_B_meta .blue with status := .full }

/-- Dissolving Shield uses a steam counter to prevent damage, then checks for its own destruction. -/
def dissolvingShield (base : CardDef) (steam : Nat) : CardDef :=
  crankItem base steam [.activated .instant false {} [{ cost := .removeCounters .steam 1 }] none false {
    body := .seqL [
      .prim (.preventNextDamage .controller (.const 1) .thisTurn none),
      .ifThen (.sourceCounterLt .steam 1) (.prim (.destroy .self_)) .nop ] }]

/-- Dissolving Shield, red. -/
def EVO_087_R : CardDef := { dissolvingShield EVO_087_R_meta 3 with status := .full }

/-- Dissolving Shield, yellow. -/
def EVO_088_Y : CardDef := { dissolvingShield EVO_088_Y_meta 2 with status := .full }

/-- Dissolving Shield, blue. -/
def EVO_089_B : CardDef := { dissolvingShield EVO_089_B_meta 1 with status := .full }

/-- Master Cog can add its counter to a Crank item in the arena or on the stack. -/
def EVO_000_Y : CardDef :=
  let filter : CardFilter := { subtypes := [.item], keywords := [.crank] }
  { WTR.draftCard EVO_000_Y_meta [.triggered .onPitch false none none {
      body := .prim (.addCounterToControlledPermanent filter .steam 1 true true) }] with status := .full }

/-- Prismatic Lens recovers a public banished item matching the revealed top card's color. -/
def EVO_071_Y : CardDef :=
  { crankItem EVO_071_Y_meta 1 [.activated .instant true {} [] none false {
      body := .prim .revealTopAndRecoverSameColorItem }] with status := .full }

/-- Boom Grenade's destruction and damage are independent instructions of the hit trigger. -/
def boomGrenade (base : CardDef) (damage : Nat) : CardDef :=
  crankItem base 1 [
    .triggered (.onAttackActionHitHeroWithSupertype (.class_ .mechanologist)) false none none {
      body := .seqL [
        .prim (.destroy .self_), .prim (.dealDamage .generic .defendingHero (.const damage)) ] }]

/-- Boom Grenade, red. -/
def EVO_084_R : CardDef := { boomGrenade EVO_084_R_meta 4 with status := .full }

/-- Boom Grenade, yellow. -/
def EVO_085_Y : CardDef := { boomGrenade EVO_085_Y_meta 3 with status := .full }

/-- Boom Grenade, blue. -/
def EVO_086_B : CardDef := { boomGrenade EVO_086_B_meta 2 with status := .full }

/-- Snapshot steam just before destruction and buff the exact attack whose Boost triggered the item. -/
def hadronCollider (base : CardDef) (steam : Nat) : CardDef :=
  let amount : VarId := ⟨0⟩
  crankItem base steam [.triggered .onBoostAttack false none none {
    body := .bindNumber amount (.sourceCounterCount .steam)
      (.destroyThen .self_ (.grant .playedCard (.addPower (.varVal amount)) .thisChainLink)) }]

/-- Hadron Collider, red. -/
def EVO_090_R : CardDef := { hadronCollider EVO_090_R_meta 4 with status := .full }

/-- Hadron Collider, yellow. -/
def EVO_091_Y : CardDef := { hadronCollider EVO_091_Y_meta 3 with status := .full }

/-- Hadron Collider, blue. -/
def EVO_092_B : CardDef := { hadronCollider EVO_092_B_meta 2 with status := .full }

/-- Match Mechanologist attack action cards in the stack or arena. -/
def mechanologistAttackActions : CardFilter :=
  { CardFilter.attackAction with supertypes := [.class_ .mechanologist] }

/-- Polarity Reversal Script reduces the defense of action cards on the qualifying link. -/
def EVO_078_R : CardDef :=
  { crankItem EVO_078_R_meta 1 [
      .static_ none .self_ (.modifyControlledAttackDefenders mechanologistAttackActions { types := [.action] } (-1))
    ] with status := .full }

/-- Penetration Script increases the power of controlled Mechanologist attack action cards. -/
def EVO_079_Y : CardDef :=
  { crankItem EVO_079_Y_meta 1 [
      .static_ none (.allMatching .controller mechanologistAttackActions) (.addPower (.const 1))
    ] with status := .full }

/-- Security Script increases the defense of controlled Mechanologist attack action cards. -/
def EVO_080_B : CardDef :=
  { crankItem EVO_080_B_meta 1 [
      .static_ none (.allMatching .controller mechanologistAttackActions) (.addDefense (.const 1))
    ] with status := .full }

/-- Mini Forcefield's Ward follows its steam counters. -/
def miniForcefield (base : CardDef) (steam : Nat) : CardDef :=
  crankItem base steam [.static_ none .self_ (.wardByCounter .steam)]

/-- Mini Forcefield, red. -/
def EVO_093_R : CardDef := { miniForcefield EVO_093_R_meta 4 with status := .full }

/-- Mini Forcefield, yellow. -/
def EVO_094_Y : CardDef := { miniForcefield EVO_094_Y_meta 3 with status := .full }

/-- Mini Forcefield, blue. -/
def EVO_095_B : CardDef := { miniForcefield EVO_095_B_meta 2 with status := .full }

/-- Overload Script grants overpower to controlled Mechanologist attack action cards. -/
def EVO_096_R : CardDef :=
  { crankItem EVO_096_R_meta 1 [
      .static_ none (.allMatching .controller mechanologistAttackActions) (.grantKeyword .overpower)
    ] with status := .full }

/-- MHz Script grants go again to controlled Mechanologist attack action cards. -/
def EVO_097_Y : CardDef :=
  { crankItem EVO_097_Y_meta 1 [
      .static_ none (.allMatching .controller mechanologistAttackActions) (.grantKeyword .goAgain)
    ] with status := .full }

/-- Autosave Script grants a hit trigger that returns the attacking card to its owner's deck. -/
def EVO_098_B : CardDef :=
  { crankItem EVO_098_B_meta 1 [
      .static_ none (.allMatching .controller mechanologistAttackActions)
        (.grantTrigger .onHit none (.prim (.moveCard .self_ .deck .bottom true)))
    ] with status := .full }

/-- Evo-equipped thresholds independently enable each part of these attacks. -/
def evoThresholdAttack (base : CardDef) (hit : Effect) : CardDef :=
  let equipped := Condition.equippedCountGe TCC.equippedEvo
  WTR.draftCard base [
    .triggered .onHitHero false none (some (equipped 1)) { body := hit },
    .static_ (some (equipped 2)) .self_ (.modifyCost (-3)),
    .static_ (some (equipped 3)) .self_ (.grantKeyword .overpower),
    .static_ (some (equipped 4)) .self_ (.addPower (.const 3))]

/-- Annihilator Engine destroys the defenders of the link that hit. -/
def EVO_054_R : CardDef :=
  { evoThresholdAttack EVO_054_R_meta (.prim (.destroyHitLinkDefenders none)) with status := .full }

/-- Terminator Tank makes the hero it hits choose a card to discard. -/
def EVO_055_R : CardDef :=
  { evoThresholdAttack EVO_055_R_meta (.prim (.discardChoice .defendingHero .any (.const 1))) with status := .full }

/-- War Machine destroys every card in the hit hero's arsenal. -/
def EVO_056_R : CardDef :=
  { evoThresholdAttack EVO_056_R_meta (.prim (.destroyArsenal .defendingHero)) with status := .full }

/-- Teklo Leveler has a conditional attack and three independent Evo-equipped thresholds. -/
def EVO_009 : CardDef :=
  let equipped := Condition.equippedCountGe TCC.equippedEvo
  { WTR.draftCard EVO_009_meta [
      .activated .action true { actionPoints := 1, resources := 3 } [] (some (equipped 1)) false
        { body := .prim .weaponAttack },
      .static_ (some (equipped 2)) .self_ (.modifyCost (-2)),
      .static_ (some (equipped 3)) .self_ (.grantKeyword .goAgain),
      .static_ (some (equipped 4)) .self_ (.addPower (.const 1))] with status := .full }

/-- Contest the Mindfield reduces all heroes' intellect while it remains functional. -/
def EVO_243_B : CardDef :=
  { WTR.draftCard EVO_243_B_meta [
      .static_ none (.allMatchingCards { anyTypes := [.hero, .demiHero] }) (.addIntellect (-1)),
      .triggered .onStartOfTurn false none none { body := .prim (.destroy .self_) }]
    with status := .full }

/-- The Hyper Driver token drains one steam counter on the controller's first Boost each turn. -/
def EVO_234 : CardDef :=
  { WTR.draftCard EVO_234_meta [
      .triggered (.onCountersEmptied .steam) false none none { body := .prim (.destroy .self_) },
      .triggered .onBoost true none none { body := .seqL [
        .prim (.removeCounter .self_ .steam (.const 1)), .prim (.gainResource .controller (.const 1)) ] }]
    with status := .full }

/-- Maxx grants Crank to the Hyper Drivers he controls and can create one after Boost. -/
def maxxHero (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .activated .action true { actionPoints := 1, resources := 2 } [] (some (.boostedThisTurn 1)) false {
      body := .prim (.createToken .controller EVO_234.id 1 [(.steam, 2)]) },
    .static_ none (.allMatching .controller { nameIn := ["Hyper Driver"], subtypes := [.item] })
      (.grantKeyword .crank)]

/-- Maxx 'The Hype' Nitro. -/
def EVO_004 : CardDef := { maxxHero EVO_004_meta with status := .full }

/-- Maxx Nitro. -/
def EVO_005 : CardDef := { maxxHero EVO_005_meta with status := .full }

/-- Banksy attacks after Crank and reloads a controlled Crank item on a hero hit. -/
def EVO_006 : CardDef :=
  { WTR.draftCard EVO_006_meta [
      .activated .action true { actionPoints := 1, resources := 1 } [] (some .crankedThisTurn) false
        { body := .prim .weaponAttack },
      .triggered .onHitHero false none none {
        body := .prim (.addCounterToControlledPermanent { subtypes := [.item], keywords := [.crank] } .steam 1 true) }]
    with status := .full }

/-- Heist installs an eligible face-up item from any banished zone under its controller. -/
def EVO_138_R : CardDef :=
  { WTR.draftCard EVO_138_R_meta [.triggered .onHitHero false none none {
      body := .prim (.acquireBanishedItem { subtypes := [.item], maxCost := some 1 }) }] with status := .full }

/-- Smash and Grab gains power and a hit trigger after its controller's second paid Boost. -/
def EVO_155_R : CardDef :=
  let boosted := Condition.boostedThisTurn 2
  { WTR.draftCard EVO_155_R_meta [
      .static_ (some boosted) .self_ (.addPower (.const 2)),
      .triggered .onHitHero false none (some boosted) {
        body := .prim (.transferPermanent .defendingHero .controller { subtypes := [.item] }) }]
    with status := .full }

/-- Already Dead fulfills its Contract for each opposing non-action card banished. -/
def EVO_236_R : CardDef :=
  { DYN.banishContract EVO_236_R_meta (.matching { excludeTypes := [.action] })
      (.banishTopAndLinkDefender none none none) with status := .full }

/-- Emboldened Blade exposes an arsenal card and rewards destroying a defense reaction. -/
def EVO_240_B : CardDef :=
  { WTR.draftCard EVO_240_B_meta [] (some {
      body := .prim (.exposeArsenalDefenseReaction none) }) with status := .full }

/-- Cogwerx equipment loads one steam counter on equip and spends it after a paid Boost. -/
def cogwerxBase (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [
    .triggered .onEquipped false none none { body := .prim (.addCounter .self_ .steam (.const 1)) },
    .activated .instant true { resources := 1 } [{ cost := .removeCounters .steam 1 }]
      (some (.boostedThisTurn 1)) false { body := reward }]

/-- Cogwerx Base Head recycles a face-up banished Mechanologist attack action card. -/
def EVO_014 : CardDef :=
  { cogwerxBase EVO_014_meta (.prim (.shuffleOneBanishedCard mechanologistAttackActions)) with status := .full }

/-- Cogwerx Base Chest gains two resources when activated. -/
def EVO_015 : CardDef :=
  { cogwerxBase EVO_015_meta (.prim (.gainResource .controller (.const 2))) with status := .full }

/-- Cogwerx Base Arms gives the next Mechanologist attack one power. -/
def EVO_016 : CardDef :=
  let filter : CardFilter := { supertypes := [.class_ .mechanologist] }
  { cogwerxBase EVO_016_meta (.grant (.nextAttack filter) (.addPower (.const 1)) .thisTurn) with status := .full }

/-- Cogwerx Base Legs gains an action point when activated. -/
def EVO_017 : CardDef :=
  { cogwerxBase EVO_017_meta (.prim (.gainAP .controller (.const 1))) with status := .full }

/-- Smashing Performance destroys a random Item after the actual discard has at least six power. -/
def EVO_237_Y : CardDef :=
  { WTR.draftCard EVO_237_Y_meta [.triggered .onAttack false none none {
      body := WTR.drawAndCheckRandomDiscard (.prim .destroyRandomArenaItem) }] with status := .full }

/-- Tick Tock Clock damages its controller on upkeep or the hero hit by a Mechanologist attack. -/
def EVO_074_R : CardDef :=
  let base := { EVO_074_R_meta with front := { EVO_074_R_meta.front with entryCounters := [(.steam, 1)] } }
  let expire := Effect.seqL [
    .prim (.destroy .self_), .prim (.dealDamage .generic .controller (.const 1)) ]
  { WTR.draftCard base [
      .triggered .onStartOfTurn false none none {
        body := .ifThen (.and_ (.sourceInArena none) (.not_ (.sourceCounterLt .steam 1)))
          (.chooseOneL [.prim (.removeCounter .self_ .steam (.const 1)), expire]) expire },
      .triggered (.onAttackActionHitHeroWithSupertype (.class_ .mechanologist)) false none none {
        body := .prim (.destroyItemsForDamage .defendingHero) }] with status := .full }

/-- Warband of Bellona offers a Charge on the next attack and rewards a yellow card moved by it. -/
def EVO_247 : CardDef :=
  let charge := Effect.prim (.putHandCardIntoSoul true {
    drawIf := some { color := some .yellow }, countsAsCharge := true })
  { WTR.draftCard EVO_247_meta [
      .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .destroySelf }] none true {
        body := .grant (.nextAttack .any) (.grantTrigger .onAttack none charge) .thisTurn }]
    with status := .full }

/-- Stasis Cell targets equipment on entering or leaving and can bar another equipment from defending. -/
def EVO_073_B : CardDef :=
  let lock : EffectDef := {
    targets := [{ kind := .anyPermanent, filter := { types := [.equipment] } }]
    body := .prim (.lockEquipmentActivations (.slot 0)) }
  { WTR.draftCard EVO_073_B_meta [
      .triggered .onEnterArena false none none lock,
      .triggered .onLeaveArena false none none lock,
      .activated .action false { actionPoints := 1 } [{ cost := .putSelfOnDeckBottom }] none true {
        body := .prim (.preventEquipmentDefense none) }]
    with status := .full }

/-- Evo Sentry Base Head transforms the equipped Base. -/
def EVO_042_R : CardDef :=
  { WTR.draftCard EVO_042_R_meta [] (some { body := .prim (.equipEvo .head) }) with status := .full }

/-- Evo Sentry Base Chest transforms the equipped Base. -/
def EVO_043_R : CardDef :=
  { WTR.draftCard EVO_043_R_meta [] (some { body := .prim (.equipEvo .chest) }) with status := .full }

/-- Evo Sentry Base Arms transforms the equipped Base. -/
def EVO_044_R : CardDef :=
  { WTR.draftCard EVO_044_R_meta [] (some { body := .prim (.equipEvo .arms) }) with status := .full }

/-- Evo Sentry Base Legs transforms the equipped Base. -/
def EVO_045_R : CardDef :=
  { WTR.draftCard EVO_045_R_meta [] (some { body := .prim (.equipEvo .legs) }) with status := .full }

/-- Evo Zoom Call can turn a hand card into a draw once equipped. -/
def EVO_050_Y : CardDef :=
  { WTR.draftCard EVO_050_Y_meta [.triggered .onEquipped false none none {
    body := .banishChosen .controller .hand true .any (.prim (.draw .controller (.const 1))) .nop
    }] (some { body := .prim (.equipEvo .head) }) with status := .full }

/-- Evo Buzz Hive generates one resource when equipped. -/
def EVO_051_Y : CardDef :=
  { WTR.draftCard EVO_051_Y_meta [
    .triggered .onEquipped false none none { body := .prim (.gainResource .controller (.const 1)) }
    ] (some { body := .prim (.equipEvo .chest) }) with status := .full }

/-- Evo Whizz Bang may strengthen an attack when equipped. -/
def EVO_052_Y : CardDef :=
  { WTR.draftCard EVO_052_Y_meta [.triggered .onEquipped false none none {
    targets := [{ kind := .attackOnChainOrQueue, minCount := 0 }]
    body := .grant (.obj (.slot 0)) (.addPower (.const 1)) .thisChainLink
    }] (some { body := .prim (.equipEvo .arms) }) with status := .full }

/-- Evo Zip Line may grant Go Again to an attack when equipped. -/
def EVO_053_Y : CardDef :=
  { WTR.draftCard EVO_053_Y_meta [.triggered .onEquipped false none none {
    targets := [{ kind := .attackOnChainOrQueue, minCount := 0 }]
    body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink
    }] (some { body := .prim (.equipEvo .legs) }) with status := .full }

/-- A Blade Break Evo which activates once per turn by destroying a card under it. -/
def evoSubcardAbility (base : CardDef) (slot : EquipSlot) (effect : EffectDef) : CardDef :=
  WTR.draftCard base [.activated .instant true {} [{ cost := .destroySubcard }] none false effect]
    (some { body := .prim (.equipEvo slot) })

/-- Evo Command Center gives the next weapon attack a draw trigger on a hit. -/
def EVO_034_Y : CardDef :=
  { evoSubcardAbility EVO_034_Y_meta .head {
    body := .grant (.nextAttack .weaponAttack)
      (.grantTrigger .onHit none (.prim (.draw .controller (.const 1)))) .thisTurn } with status := .full }

/-- Evo Engine Room reduces the next weapon attack's activation cost. -/
def EVO_035_Y : CardDef :=
  { evoSubcardAbility EVO_035_Y_meta .chest {
    body := .grant (.nextAttack .weaponAttack) (.modifyCost (-1)) .thisTurn } with status := .full }

/-- Evo Smoothbore increases the power of the next weapon attack. -/
def EVO_036_Y : CardDef :=
  { evoSubcardAbility EVO_036_Y_meta .arms {
    body := .grant (.nextAttack .weaponAttack) (.addPower (.const 1)) .thisTurn } with status := .full }

/-- Evo Thruster gives one weapon an additional attack this turn. -/
def EVO_037_Y : CardDef :=
  { evoSubcardAbility EVO_037_Y_meta .legs {
    targets := [{ kind := .anyWeapon }]
    body := .grant (.obj (.slot 0)) .additionalWeaponAttack .thisTurn } with status := .full }

/-- Evo Data Mine draws a card before the controller puts a hand card on top of their deck. -/
def EVO_046_Y : CardDef :=
  { evoSubcardAbility EVO_046_Y_meta .head { body := .seqL [
    .prim (.draw .controller (.const 1)), .prim (.putHandOnDeck .controller .top) ]
    } with status := .full }

/-- Evo Battery Pack adds a steam counter to a controlled Item with Crank. -/
def EVO_047_Y : CardDef :=
  { evoSubcardAbility EVO_047_Y_meta .chest {
    body := .prim (.addCounterToControlledPermanent { subtypes := [.item], keywords := [.crank] } .steam 1 false)
    } with status := .full }

/-- Evo Cogspitter lets the controller put an eligible low-cost Item directly into the arena. -/
def EVO_048_Y : CardDef :=
  { evoSubcardAbility EVO_048_Y_meta .arms {
    body := .prim (.putHandPermanent .controller { subtypes := [.item], maxCost := some 1 })
    } with status := .full }

/-- Evo Charging Rods creates a Quicken token. -/
def EVO_049_Y : CardDef :=
  { evoSubcardAbility EVO_049_Y_meta .legs {
    body := .prim (.createToken .controller WTR.WTR_225.id 1) } with status := .full }

/-- Dust from the Chrome Caverns is the Ash associated with Cromai. -/
def EVO_246_R : CardDef :=
  { UPR.ashMaterial EVO_246_R_meta "Cromai" with status := .full }

/-- Shriek Razors can return for two Silver and weaken an action card defending an Assassin attack. -/
def EVO_235 : CardDef :=
  let assassin : CardFilter := { supertypes := [.class_ .assassin] }
  { WTR.draftCard EVO_235_meta [
    DYN.silverRecovery (.prim .equipSelfFromGraveyard),
    .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      targets := [{ kind := .cardDefendingAttack assassin, filter := .attackAction }]
      body := .grant (.obj (.slot 0)) (.addDefense (.const (-1))) .thisCombatChain } ]
    with status := .full }

/-- Symbiosis Shot spends steam to attack and gains steam from controlled Mechanologist item entries. -/
def EVO_003 : CardDef :=
  let item : CardFilter := { supertypes := [.class_ .mechanologist], subtypes := [.item] }
  let add := Effect.prim (.addCounter .self_ .steam (.const 1))
  { WTR.draftCard EVO_003_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .removeCounters .steam 1 }]
      none false { body := .prim .weaponAttack },
    .triggered (.onControlledPermanentEnters item) false none none {
      body := .ifThen (.sourceCounterLt .steam 6) (.may add .nop) .nop } ] with status := .full }

/-- Adaptive Plating moves between armor slots and may Galvanize when it defends. -/
def EVO_013 : CardDef := { WTR.draftCard EVO_013_meta [
  WTR.modularEquipmentAction,
  .triggered .onDefend false none none { body := .prim (.galvanize (.defense 2)) } ]
  with status := .full }

/-- Demolition Protocol clears steam counters, choosing up to one target for each equipped Evo. -/
def EVO_057_R : CardDef :=
  { WTR.draftCard EVO_057_R_meta [
      .triggered .onAttackHero false none none {
        body := .prim (.equipmentOperation (.clearCountersByEquippedCount .defendingHero TCC.equippedEvo .any .steam)) } ]
    with status := .full }

/-- Pulsewave Protocol adds an action whose defense is strictly below the equipped Evo count. -/
def EVO_058_Y : CardDef :=
  { WTR.draftCard EVO_058_Y_meta [
      .triggered .onAttackHero false none none {
        body := .prim (.revealHandSubset .defendingHero 0 false (.defendActionBelowEquippedCount TCC.equippedEvo)) } ]
    with status := .full }

/-- Meganetic Protocol requires defending equipment with -1 Defense counters. -/
def EVO_059_B : CardDef :=
  { WTR.draftCard EVO_059_B_meta [.static_ none .self_ (.requireCounterEquipmentDefenseByEquipped TCC.equippedEvo)]
    with status := .full }

/-- Hyper Scrapper banishes X Items and checks which cards paid for the attack. -/
def EVO_100_B : CardDef :=
  let item : CardFilter := { subtypes := [.item] }
  let hyperDriver : CardFilter := { nameIn := ["Hyper Driver"] }
  let reward := Effect.seqL [
    .prim (.gainResource .controller (.const 6)),
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink ]
  { WTR.draftCard EVO_100_B_meta [.triggered .onAttack false none none {
      body := .seqL [
        .grant .self_ (.addPower (.banishedForPlayCount .any)) .thisChainLink,
        .ifThen (.banishedForPlayMatches hyperDriver 3) reward .nop ] }]
    (some { extraCosts := [{ cost := .banishVariableFromGraveyard item }], body := .nop })
    with status := .full }

/-- Meganetic Lockwave marks one of the target hero's nominated equipment as a required defender. -/
def EVO_143_B : CardDef :=
  { WTR.draftCard EVO_143_B_meta [] (some {
      targets := [{ kind := .hero }],
      body := .prim (.equipmentOperation (.chooseRequiredDefender (.ownerOfSlot 0))) })
    with status := .full }

/-- Moonshot pays XX and destroys X Hyper Drivers, then gains power and conditional overpower. -/
def EVO_140_Y : CardDef :=
  let driver : CardFilter := { nameIn := ["Hyper Driver"] }
  let rules := WTR.draftCard EVO_140_Y_meta [
    .triggered .onAttack false none none {
      body := .grant .self_ (.addPower (.xValueTimes 3)) .thisChainLink },
    .static_ none .self_ (.grantKeywordAtPower .overpower 10) ]
    (some { extraCosts := [{ cost := .destroyVariablePermanents driver }] })
  { rules with front := { rules.front with playRequirement := some (.boostedAtLeast 1) }, status := .full }

/-- System Reset banishes the chosen items and returns the physical cards in a separate order. -/
def EVO_145_Y : CardDef :=
  { WTR.draftCard EVO_145_Y_meta [] (some { body := .prim (.banishedCardEffect (.resetItems)) })
    with status := .full }

/-- Tome draws before offering its red pitches, then banishes the remaining hand if declined. -/
def EVO_245_R : CardDef :=
  let draw (count : Int) := Effect.prim (.draw .controller (.const count))
  let red : CardFilter := { color := some .red }
  { WTR.draftCard EVO_245_R_meta [] (some { body := .seqL [
      .ifThen (.controllerHasTalent .royal) (draw 2) (draw 1),
      .prim (.banishedCardEffect (.pitchOrBanishHand red 2)) ] })
    with status := .full }

/-- Fabricate declares two distinct modes and resolves them in printed order (CR 1.7.5b). -/
def EVO_146_R : CardDef :=
  let modes : List (String × Effect) := [
    ("Equip a Proto", .prim (.equipmentOperation .equipProto)),
    ("Evos +1 defense", .prim (.equipmentOperation .increaseEvoDefense)),
    ("Put Fabricate under an Evo", .prim (.equipmentOperation .putSourceUnderEvo)),
    ("May banish an Evo to draw", .prim (.banishHandThenDraw .controller { subtypes := [.evo] } 1)) ]
  let pairs := modes.zipIdx.flatMap fun ((firstLabel, first), index) =>
    (modes.drop (index + 1)).map fun (secondLabel, second) =>
      { label := some (firstLabel ++ " / " ++ secondLabel), body := .seqL [first, second] : ModeSpec }
  { WTR.draftCard EVO_146_R_meta [] (some { modes := pairs }) with status := .full }

/-- A Breaker transforms its Base and optional Hyper Drivers and can spend sub-cards after Boost. -/
def evoBreaker (base : CardDef) (slot : EquipSlot) (trigger : Trigger)
    (reward : EvoBreakerReward) : CardDef :=
  WTR.draftCard base [
      .triggered trigger false none none {
        body := .prim (.equipmentOperation (.useEvoBreakerMaterial reward)) } ]
    (some { body := .prim (.equipmentOperation (.chooseEvoBreakerMaterials slot)) })

/-- Evo Circuit Breaker recycles two banished attack actions after Boost. -/
def EVO_030_R : CardDef :=
  { evoBreaker EVO_030_R_meta .head .onBoost .shuffleAttacks with status := .full }

/-- Evo Atom Breaker may trade a material for two resources after Boost. -/
def EVO_031_R : CardDef :=
  { evoBreaker EVO_031_R_meta .chest .onBoost .resources with status := .full }

/-- Evo Face Breaker strengthens the attack action used to Boost. -/
def EVO_032_R : CardDef :=
  { evoBreaker EVO_032_R_meta .arms .onBoostAttack .attackPower with status := .full }

/-- Evo Mach Breaker may trade a material for a Quicken token after Boost. -/
def EVO_033_R : CardDef :=
  { evoBreaker EVO_033_R_meta .legs .onBoost .quicken with status := .full }

/-- Hyper-X3 collects the exact Drivers banished for Boost and checks its materials on resolution. -/
def EVO_011 : CardDef :=
  let driver : CardFilter := { nameIn := ["Hyper Driver"] }
  { WTR.draftCard EVO_011_meta [
      .triggered (.onBoostBanishMatching driver) false none none {
        body := .prim (.equipmentOperation .attachBoostBanishedCard) },
      .triggered (.onMatchingSubcardAttached driver) true none none {
        body := .prim (.equipmentOperation (.drawWithMatchingSubcards driver 3)) } ]
    with status := .full }

/-- Steel Soul gear transforms a Base and triggers when the other card is a differently named Evo. -/
def evoSteelSoul (base : CardDef) (slot : EquipSlot) (reward : Effect) : CardDef :=
  WTR.draftCard base [
      .triggered .onTransformDifferentEvo false none none { body := reward } ]
    (some { body := .prim (.equipEvo slot) })

/-- Evo Steel Soul Memory increases the controller's hero's intellect this turn. -/
def EVO_026_B : CardDef :=
  { evoSteelSoul EVO_026_B_meta .head
      (.grant (.hero .controller) (.addIntellect 1) .thisTurn) with status := .full }

/-- Evo Steel Soul Processor gives two resources for each qualifying transformation. -/
def EVO_027_B : CardDef :=
  { evoSteelSoul EVO_027_B_meta .chest (.prim (.gainResource .controller (.const 2))) with status := .full }

/-- Evo Steel Soul Controller optionally places a six-power attack fifth in the deck. -/
def EVO_028_B : CardDef :=
  let attack : CardFilter := { CardFilter.attackAction with minPower := some 6, maxPower := some 6 }
  { evoSteelSoul EVO_028_B_meta .arms (.prim (.equipmentOperation (.recoverCardAtDepth attack 4)))
    with status := .full }

/-- Evo Steel Soul Tower gains an action point during its controller's action phase. -/
def EVO_029_B : CardDef :=
  { evoSteelSoul EVO_029_B_meta .legs (.prim (.gainAP .controller (.const 1))) with status := .full }

/-- The Teklovossen heroes play banished Evos and can pay to play their next Evo at instant speed. -/
def teklovossenHero (base : CardDef) : CardDef :=
  let evos : CardFilter := { subtypes := [.evo] }
  WTR.draftCard base [
    .static_ none .self_ (.playMatchingFromBanished evos),
    .activated .instant true { resources := 3 } [] none false {
      body := .grant (.player .controller) (.nextCardAsInstant evos (drawOnUse := true)) .thisTurn } ]

/-- Teklovossen, Esteemed Magnate, the adult hero. -/
def EVO_007 : CardDef := { teklovossenHero EVO_007_meta with status := .full }

/-- Teklovossen, the young hero. -/
def EVO_008 : CardDef := { teklovossenHero EVO_008_meta with status := .full }

/-- The Dash heroes see their deck top and can play eligible Items from it once per turn. -/
def dashDeckHero (base : CardDef) : CardDef :=
  let item : CardFilter := { supertypes := [.class_ .mechanologist], subtypes := [.item], maxCost := some 1 }
  WTR.draftCard base [
    .static_ none .self_ .lookAtOwnDeckTop,
    .static_ none .self_ (.playDeckTopAsInstant item 1) ]

/-- Dash I/O, the adult hero. -/
def EVO_001 : CardDef := { dashDeckHero EVO_001_meta with status := .full }

/-- Dash, Database, the young hero. -/
def EVO_002 : CardDef := { dashDeckHero EVO_002_meta with status := .full }

/-- Singularity forms Teklovossen, the Mechropotent, from all six required materials. -/
def EVO_010_R : CardDef :=
  let front := WTR.draftCard EVO_010_R_meta [] (some { body := .prim (.equipmentOperation .formMechropotent) })
  let reward : Effect := .prim (.discardChoice .defendingHero .any (.const 1))
  let abilities : List Ability := [
    .activated .action false { actionPoints := 1, resources := 3 } [{ cost := .banishCardsFromSoul 2 }] none false
      { body := .prim (.arenaAttack .evo) },
    .triggered .onAttackHero false none none { body := reward },
    .static_ none (.allMatching .controller mechanologistAttackActions) (.grantKeyword .goAgain),
    .static_ none .self_ (.countsAsEquippedEvos 4) ]
  { front with back := front.back.map (fun face => { face with abilities }), status := .full }

/-- Behavior overrides for the generated EVO metadata. -/
def overrides : List CardDef := [
  EVO_001, EVO_002, EVO_007, EVO_008, EVO_010_R, EVO_011,
  EVO_026_B, EVO_027_B, EVO_028_B, EVO_029_B,
  EVO_030_R, EVO_031_R, EVO_032_R, EVO_033_R,
  EVO_245_R,
  EVO_140_Y, EVO_143_B, EVO_145_Y, EVO_146_R,
  EVO_057_R, EVO_058_Y, EVO_059_B, EVO_100_B,
  EVO_003,
  EVO_235,
  EVO_246_R,
  EVO_034_Y, EVO_035_Y, EVO_036_Y, EVO_037_Y, EVO_046_Y, EVO_047_Y, EVO_048_Y, EVO_049_Y,
  EVO_042_R, EVO_043_R, EVO_044_R, EVO_045_R, EVO_050_Y, EVO_051_Y, EVO_052_Y, EVO_053_Y,
  EVO_073_B,
  EVO_074_R, EVO_247,
  EVO_237_Y,
  EVO_013, EVO_014, EVO_015, EVO_016, EVO_017,
  EVO_138_R, EVO_155_R, EVO_236_R, EVO_240_B,
  EVO_004, EVO_005, EVO_006, EVO_234,
  EVO_009, EVO_054_R, EVO_055_R, EVO_056_R, EVO_243_B,
  EVO_078_R, EVO_079_Y, EVO_080_B, EVO_093_R, EVO_094_Y, EVO_095_B, EVO_096_R, EVO_097_Y, EVO_098_B,
  EVO_000_Y, EVO_071_Y, EVO_084_R, EVO_085_Y, EVO_086_B, EVO_090_R, EVO_091_Y, EVO_092_B,
  EVO_070_B, EVO_072_Y, EVO_081_R, EVO_082_Y, EVO_083_B, EVO_087_R, EVO_088_Y, EVO_089_B,
  EVO_075_B, EVO_076_B, EVO_077_B, EVO_244_B,
  EVO_144_Y, EVO_150_R, EVO_151_Y, EVO_152_B, EVO_239_B, EVO_242_B, EVO_248_R,
  EVO_101_R, EVO_102_R, EVO_103_Y, EVO_104_B, EVO_108_R, EVO_109_Y,
  EVO_110_B, EVO_126_R, EVO_127_Y, EVO_128_B, EVO_129_R, EVO_130_Y,
  EVO_131_B, EVO_132_R, EVO_133_Y, EVO_134_B, EVO_135_R, EVO_136_Y,
  EVO_137_B,
  EVO_210_R, EVO_211_Y, EVO_212_B, EVO_213_R, EVO_214_Y, EVO_215_B,
  EVO_153_R, EVO_238_B,
  EVO_060_B, EVO_061_R, EVO_062_Y, EVO_063_B, EVO_068_Y,

  EVO_105_R, EVO_106_Y, EVO_107_B, EVO_111_R, EVO_112_Y, EVO_113_B, EVO_114_R, EVO_115_Y, EVO_116_B, EVO_141_B,
  EVO_065_Y, EVO_225_R, EVO_226_Y, EVO_227_B,
  EVO_142_R,
  EVO_231_R, EVO_232_Y, EVO_233_B,
  EVO_222_R, EVO_223_Y, EVO_224_B, EVO_228_R, EVO_229_Y, EVO_230_B,
  EVO_147_R, EVO_148_Y, EVO_149_B, EVO_177_R, EVO_178_Y, EVO_179_B, EVO_183_R, EVO_184_Y, EVO_185_B,
  EVO_154_R, EVO_192_R, EVO_193_Y, EVO_194_B, EVO_195_R, EVO_196_Y,
  EVO_197_B, EVO_204_R, EVO_205_Y, EVO_206_B, EVO_207_R, EVO_208_Y,
  EVO_209_B,
  EVO_018, EVO_019, EVO_020, EVO_021,
  EVO_117_R, EVO_118_Y, EVO_119_B, EVO_120_R, EVO_121_Y, EVO_122_B,
  EVO_123_R, EVO_124_Y, EVO_125_B, EVO_156_R, EVO_157_Y,
  EVO_158_B, EVO_162_R, EVO_163_Y, EVO_164_B, EVO_165_R, EVO_166_Y,
  EVO_167_B, EVO_168_R, EVO_169_Y, EVO_170_B, EVO_171_R, EVO_172_Y,
  EVO_173_B, EVO_186_R, EVO_187_Y, EVO_188_B, EVO_189_R, EVO_190_Y,
  EVO_191_B, EVO_198_R, EVO_199_Y, EVO_200_B, EVO_201_R, EVO_202_Y,
  EVO_203_B, EVO_217_Y, EVO_218_B, EVO_241_B]

/-- Logical cards first printed in the Bright Lights booster. -/
def evoCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.EVO

end
