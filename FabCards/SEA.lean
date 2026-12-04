module

public import FabCards.SEA.Meta
public import FabCards.ARC
public import FabCards.DYN
public import FabCards.ROS

@[expose] public section

namespace FabCards.SEA

open Fab FabCards.SEA.Meta

/-- A Harpoon arrow with no additional printed effects. -/
def SEA_092_B : CardDef := { SEA_092_B_meta with status := .full }

/-- Monkey Powder prepares one arrow attack before drawing a card. -/
def SEA_102_R : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  { WTR.draftCard SEA_102_R_meta [] (some { body := .seqL [
        .grant (.nextAttack arrow) (.addPower (.const 1)) .thisTurn,
        .grant (.nextAttack arrow) (.grantKeyword .overpower) .thisTurn,
        .prim (.draw .controller (.const 1)) ] }) with status := .full }

/-- Dry Powder Shot uses the face-up arsenal entry trigger. -/
def SEA_106_R : CardDef := { ARC.headShot SEA_106_R_meta with status := .full }

/-- Swift Shot gets Go Again for the turn when it enters arsenal face up. -/
def SEA_110_R : CardDef := { WTR.draftCard SEA_110_R_meta [
    .triggered .onArsenalFaceUp false none none {
      body := .grant .self_ (.grantKeyword .goAgain) .thisTurn } ] with status := .full }

/-- Pirate equipment with a destruction cost and Go Again at action speed. -/
def pirateEquipmentAction (base : CardDef) (resources : Nat) (body : Effect) : CardDef :=
  WTR.draftCard base [.activated .action false { actionPoints := 1, resources }
      [{ cost := .destroySelf }] none true { body }]

/-- Blue Sea Tricorn can be spent to draw one card. -/
def SEA_126 : CardDef :=
  { pirateEquipmentAction SEA_126_meta 3 (.prim (.draw .controller (.const 1))) with status := .full }

/-- Buccaneer's Bounty can be spent to gain a resource. -/
def SEA_127 : CardDef :=
  { pirateEquipmentAction SEA_127_meta 0 (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Fish Fingers increases the power of the next attack. -/
def SEA_128 : CardDef :=
  { pirateEquipmentAction SEA_128_meta 1
      (.grant (.nextAttack {}) (.addPower (.const 1)) .thisTurn) with status := .full }

/-- Peg Leg grants Go Again to the next attack. -/
def SEA_129 : CardDef :=
  { pirateEquipmentAction SEA_129_meta 3
      (.grant (.nextAttack {}) (.grantKeyword .goAgain) .thisTurn) with status := .full }

/-- Materialize a High Tide modifier while two blue cards are in the pitch zone. -/
def highTide (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  let blue : CardFilter := { color := some .blue }
  WTR.draftCard base [.static_ (some (.zoneCountGe .controller .pitch blue 2)) .self_ modifier]

/-- Conqueror has two live High Tide benefits and rewards each arsenal card it destroys. -/
def SEA_130_R : CardDef :=
  let bonus := (highTide SEA_130_R_meta (.addPower (.const 1))).front.abilities
  let again := (highTide SEA_130_R_meta (.grantKeyword .goAgain)).front.abilities
  { WTR.draftCard SEA_130_R_meta (bonus ++ again ++ [
    .triggered .onHitHero false none none { body := .prim (.destroyArsenal .defendingHero (some DYN.DYN_243.id)) }
    ]) with status := .full }

/-- Turn a public graveyard card face down on a hit, rewarding yellow. -/
def pilferTheWreck (base : CardDef) : CardDef :=
  { WTR.draftCard base [.triggered .onHitHero false none none {
      body := .prim (.concealPublicCards (.choose {
        scope := .graveyard (some .defendingHero), optional := true,
        reward := some ({ color := some .yellow }, DYN.DYN_243.id) })) }] with
    status := .full }

/-- Pilfer the Wreck, red. -/
def SEA_138_R : CardDef := { pilferTheWreck SEA_138_R_meta with status := .full }
/-- Pilfer the Wreck, yellow. -/
def SEA_139_Y : CardDef := { pilferTheWreck SEA_139_Y_meta with status := .full }
/-- Pilfer the Wreck, blue. -/
def SEA_140_B : CardDef := { pilferTheWreck SEA_140_B_meta with status := .full }

/-- Reveal and pitch a matching blue deck-top card when attacking. -/
def saltwaterSwell (base : CardDef) : CardDef :=
  { WTR.draftCard base [.triggered .onAttack false none none {
      body := .prim (.revealDeckTop (.pitchMatching { color := some .blue })) }] with status := .full }

/-- Saltwater Swell, red. -/
def SEA_141_R : CardDef := { saltwaterSwell SEA_141_R_meta with status := .full }
/-- Saltwater Swell, yellow. -/
def SEA_142_Y : CardDef := { saltwaterSwell SEA_142_Y_meta with status := .full }
/-- Saltwater Swell, blue. -/
def SEA_143_B : CardDef := { saltwaterSwell SEA_143_B_meta with status := .full }

/-- Compare live attack power against the revealed top card, then destroy the deck top on a hit. -/
def crashDownTheGates (base : CardDef) : CardDef :=
  { WTR.draftCard base [
      .triggered .onAttackHero false none none { body := .prim (.revealDeckTop (.compareAttackPower .defendingHero 2)) },
      .triggered .onHitHero false none none { body := .destroyDeckTop .defendingHero {} .nop } ] with
    status := .full }

/-- Crash Down the Gates, red. -/
def SEA_198_R : CardDef := { crashDownTheGates SEA_198_R_meta with status := .full }
/-- Crash Down the Gates, yellow. -/
def SEA_199_Y : CardDef := { crashDownTheGates SEA_199_Y_meta with status := .full }
/-- Crash Down the Gates, blue. -/
def SEA_200_B : CardDef := { crashDownTheGates SEA_200_B_meta with status := .full }

/-- After hitting a Pirate hero, tap that hero or one of their Allies. -/
def walkThePlank (base : CardDef) : CardDef :=
  { WTR.draftCard base [
      .triggered .onHitHero false none (some (.activeDefenderSupertype (.class_ .pirate))) {
        body := .prim (.tapHeroOrPermanent .defendingHero { subtypes := [.ally] }) } ] with status := .full }

/-- Walk the Plank, red. -/
def SEA_235_R : CardDef := { walkThePlank SEA_235_R_meta with status := .full }
/-- Walk the Plank, yellow. -/
def SEA_236_Y : CardDef := { walkThePlank SEA_236_Y_meta with status := .full }
/-- Walk the Plank, blue. -/
def SEA_237_B : CardDef := { walkThePlank SEA_237_B_meta with status := .full }

/-- Battalion Barque, red. -/
def SEA_152_R : CardDef := { highTide SEA_152_R_meta (.addPower (.const 2)) with status := .full }

/-- Battalion Barque, yellow. -/
def SEA_153_Y : CardDef := { highTide SEA_153_Y_meta (.addPower (.const 2)) with status := .full }

/-- Battalion Barque, blue. -/
def SEA_154_B : CardDef := { highTide SEA_154_B_meta (.addPower (.const 2)) with status := .full }

/-- Swiftwater Sloop, red. -/
def SEA_166_R : CardDef := { highTide SEA_166_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Swiftwater Sloop, yellow. -/
def SEA_167_Y : CardDef := { highTide SEA_167_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Swiftwater Sloop, blue. -/
def SEA_168_B : CardDef := { highTide SEA_168_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Gain the printed amount of life when this card enters its owner's graveyard. -/
def lifeOnGraveyardEntry (base : CardDef) (count : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onEnterGraveyard false none none {
    body := .prim (.gainLife .controller (.const count)) }]

/-- Fiddler's Green, red. -/
def SEA_212_R : CardDef := { lifeOnGraveyardEntry SEA_212_R_meta 3 with status := .full }
/-- Fiddler's Green, yellow. -/
def SEA_213_Y : CardDef := { lifeOnGraveyardEntry SEA_213_Y_meta 2 with status := .full }
/-- Fiddler's Green, blue. -/
def SEA_214_B : CardDef := { lifeOnGraveyardEntry SEA_214_B_meta 1 with status := .full }
/-- Sirens of Safe Harbor, red. -/
def SEA_226_R : CardDef := { lifeOnGraveyardEntry SEA_226_R_meta 1 with status := .full }
/-- Sirens of Safe Harbor, yellow. -/
def SEA_227_Y : CardDef := { lifeOnGraveyardEntry SEA_227_Y_meta 1 with status := .full }
/-- Sirens of Safe Harbor, blue. -/
def SEA_228_B : CardDef := { lifeOnGraveyardEntry SEA_228_B_meta 1 with status := .full }

/-- Strike Gold creates one Gold when it hits. -/
def strikeGold (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHit false none none {
      body := .prim (.createToken .controller DYN.DYN_243.id 1) }]

/-- Strike Gold, red. -/
def SEA_229_R : CardDef := { strikeGold SEA_229_R_meta with status := .full }

/-- Strike Gold, yellow. -/
def SEA_230_Y : CardDef := { strikeGold SEA_230_Y_meta with status := .full }

/-- Strike Gold, blue. -/
def SEA_231_B : CardDef := { strikeGold SEA_231_B_meta with status := .full }

/-- Claw of Vynserakai is a one-resource dagger with Spellvoid. -/
def SEA_257 : CardDef := { WTR.draftCard SEA_257_meta [WTR.weaponAttackAbility 1] with status := .full }

/-- Everbloom chooses a graveyard action using the life gained before this half resolves. -/
def SEA_258_B : CardDef :=
  let recover := Effect.prim (.putFromAnyGraveyardOnBottom { types := [.action] } false none
    (some (.lifeGainedThisTurn .controller)))
  { ROS.meldWithLife SEA_258_B_meta recover with status := .full }

/-- Consign to Cosmos counts all of the hero's arcane damage before selecting graveyard cards. -/
def SEA_259_Y : CardDef :=
  let banish := Effect.prim (.banishChosenGraveyardCard .arcaneDamageTotalThisTurn
    [{ types := [.instant] }, { subtypes := [.aura] }])
  { ROS.meldWithShock SEA_259_Y_meta banish with status := .full }

/-- Redspine Manta taps to put a chosen arrow from hand into arsenal face up. -/
def SEA_094 : CardDef :=
  { WTR.draftCard SEA_094_meta [.activated .action false { actionPoints := 1 } [{ cost := .tapSource }]
      none true { body := .prim (.putRequiredHandArsenal .controller { subtypes := [.arrow] }) }]
    with status := .full }

/-- Load a chosen arrow and give it one power for this turn after paying the Fins' cost. -/
def SEA_097 : CardDef :=
  { WTR.draftCard SEA_097_meta [.activated .action false { resources := 1, actionPoints := 1 }
      [{ cost := .destroySelf }] none true {
        body := .prim (.putRequiredHandArsenal .controller { subtypes := [.arrow] } (some 1)) }]
    with status := .full }

/-- Old Knocker taps the hero and destroys itself to gain a resource. -/
def SEA_182 : CardDef :=
  { WTR.draftCard SEA_182_meta [.activated .instant false {} [{ cost := .tapHero }, { cost := .destroySelf }]
    none false { body := .prim (.gainResource .controller (.const 1)) }]
    with status := .full }

/-- Quartermaster's Boots grant Go Again to the next non-attack action card. -/
def SEA_185 : CardDef := { WTR.draftCard SEA_185_meta [
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .destroySelf }] none true {
      body := .grant (.player .controller) .nextNonAttackActionGoAgain .thisTurn }]
  with status := .full }

/-- Golden Cog enters with steam, and consumes one counter or expires at the start of the turn. -/
def SEA_042 : CardDef :=
  let destroy := Effect.prim (.destroy .self_)
  let spend := Effect.prim (.removeCounter .self_ .steam (.const 1))
  { SEA_042_meta with
    front :=
      { SEA_042_meta.front with
        entryCounters := [(.steam, 1)]
        abilities := [.triggered .onStartOfTurn false none none {
          body := .ifThen (.sourceCounterLt .steam 1) destroy (.chooseOneL [spend, destroy]) }] }
    status := .full }

/-- On defense, Cogwerx Tinker Rings make one Golden Cog before Blade Break applies. -/
def SEA_008 : CardDef := { WTR.draftCard SEA_008_meta [
    .triggered .onDefend false none none { body := .prim (.createToken .controller SEA_042.id 1) }]
  with status := .full }

/-- A defender can destroy one controlled Item to create a Golden Cog. -/
def galvanizeCog (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .prim (.galvanize (.token SEA_042.id)) }]

/-- Goldwing Turbine prepares the next Mechanologist attack and creates one Golden Cog. -/
def goldwingTurbine (base : CardDef) (bonus : Int) : CardDef :=
  let target : CardFilter := { supertypes := [.class_ .mechanologist] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack target) (.addPower (.const bonus)) .thisTurn,
    .prim (.createToken .controller SEA_042.id 1) ] })

/-- Teeth of the Cog, red. -/
def SEA_030_R : CardDef := { galvanizeCog SEA_030_R_meta with status := .full }

/-- Teeth of the Cog, yellow. -/
def SEA_031_Y : CardDef := { galvanizeCog SEA_031_Y_meta with status := .full }

/-- Teeth of the Cog, blue. -/
def SEA_032_B : CardDef := { galvanizeCog SEA_032_B_meta with status := .full }

/-- Tough Old Wrench, red. -/
def SEA_033_R : CardDef := { galvanizeCog SEA_033_R_meta with status := .full }

/-- Tough Old Wrench, yellow. -/
def SEA_034_Y : CardDef := { galvanizeCog SEA_034_Y_meta with status := .full }

/-- Tough Old Wrench, blue. -/
def SEA_035_B : CardDef := { galvanizeCog SEA_035_B_meta with status := .full }

/-- Goldwing Turbine, red. -/
def SEA_036_R : CardDef := { goldwingTurbine SEA_036_R_meta 3 with status := .full }

/-- Goldwing Turbine, yellow. -/
def SEA_037_Y : CardDef := { goldwingTurbine SEA_037_Y_meta 2 with status := .full }

/-- Goldwing Turbine, blue. -/
def SEA_038_B : CardDef := { goldwingTurbine SEA_038_B_meta 1 with status := .full }

/-- Golden Skywarden can repeat Galvanize after each Golden Cog it destroys. -/
def SEA_004_Y : CardDef := { WTR.draftCard SEA_004_Y_meta [
    .triggered .onDefend false none none { body := .prim (.galvanize (.defenseAndGold 1 DYN.DYN_243.id true)) }]
  with status := .full }

/-- Patch the Hole recovers a card from the controller's arsenal. -/
def SEA_096 : CardDef := { WTR.draftCard SEA_096_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .prim (.privateCardMove .recoverArsenal) }]
  with status := .full }

/-- On attack, exchange an eligible yellow card for a draw and Gold. -/
def discardYellowForGold (base : CardDef) : CardDef :=
  let yellow : CardFilter := { color := some .yellow }
  let reward : Effect := .seqL [
    .prim (.draw .controller (.const 1)), .prim (.createToken .controller DYN.DYN_243.id 1)]
  let pay := Effect.discardChosen .controller yellow yellow reward .nop
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .ifThen (.zoneCountGe .controller .hand yellow 1) (.may pay .nop) .nop }]

/-- Golden Tipple, red. -/
def SEA_159_R : CardDef := { discardYellowForGold SEA_159_R_meta with status := .full }

/-- Golden Tipple, yellow. -/
def SEA_160_Y : CardDef := { discardYellowForGold SEA_160_Y_meta with status := .full }

/-- Golden Tipple, blue. -/
def SEA_161_B : CardDef := { discardYellowForGold SEA_161_B_meta with status := .full }

/-- Swindler's Grift, red. -/
def SEA_169_R : CardDef := { discardYellowForGold SEA_169_R_meta with status := .full }

/-- Swindler's Grift, yellow. -/
def SEA_170_Y : CardDef := { discardYellowForGold SEA_170_Y_meta with status := .full }

/-- Swindler's Grift, blue. -/
def SEA_171_B : CardDef := { discardYellowForGold SEA_171_B_meta with status := .full }

/-- On attack, the controller may search for a Nimblism to reveal and take into hand. -/
def nimby (base : CardDef) : CardDef :=
  let search := Effect.prim (.searchDeck .controller { nameIn := ["Nimblism"] } (some 1) .hand true none)
  WTR.draftCard base [.triggered .onAttack false none none { body := .may search .nop }]

/-- Nimby, red. -/
def SEA_220_R : CardDef := { nimby SEA_220_R_meta with status := .full }

/-- Nimby, yellow. -/
def SEA_221_Y : CardDef := { nimby SEA_221_Y_meta with status := .full }

/-- Nimby, blue. -/
def SEA_222_B : CardDef := { nimby SEA_222_B_meta with status := .full }

/-- Prepare an arrow attack and offer to load a selected arrow face up. -/
def callInBigGuns (base : CardDef) (power : Int) : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack arrow) (.addPower (.const power)) .thisTurn,
    .prim (.putHandArsenal .controller arrow false) ] })

/-- Call in the Big Guns, red. -/
def SEA_120_R : CardDef := { callInBigGuns SEA_120_R_meta 3 with status := .full }

/-- Call in the Big Guns, yellow. -/
def SEA_121_Y : CardDef := { callInBigGuns SEA_121_Y_meta 2 with status := .full }

/-- Call in the Big Guns, blue. -/
def SEA_122_B : CardDef := { callInBigGuns SEA_122_B_meta 1 with status := .full }

/-- Sacrifice Unicycle to untap one controlled Cog. -/
def SEA_010 : CardDef :=
  { WTR.draftCard SEA_010_meta [.activated .instant false {} [{ cost := .destroySelf }] none false {
    body := .prim (.untapPermanents .controller { subtypes := [.cog] } 1 false) }] with status := .full }

/-- Lubricate allows the player to untap up to three different Cogs. -/
def SEA_022_B : CardDef :=
  { WTR.draftCard SEA_022_B_meta [] (some {
    body := .prim (.untapPermanents .controller { subtypes := [.cog] } 3 true) }) with status := .full }

/-- Strengthen the next matching attack before offering an untap. -/
def prepareAndUntap (base : CardDef) (attack : CardFilter) (power : Int) (untap : Effect) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack attack) (.addPower (.const power)) .thisTurn, untap ] })

/-- The three Mechanologist preparations apply to a Mechanologist attack. -/
def mechanologistAttack : CardFilter := { supertypes := [.class_ .mechanologist] }

/-- Draw Back the Hammer may untap a Gun. -/
def SEA_039_R : CardDef :=
  { prepareAndUntap SEA_039_R_meta mechanologistAttack 4
      (.prim (.untapPermanents .controller { subtypes := [.gun] } 1 true)) with status := .full }

/-- Perk Up may untap the hero who controls it. -/
def SEA_040_R : CardDef :=
  { prepareAndUntap SEA_040_R_meta mechanologistAttack 4
      (.may (.prim (.untapHero .controller)) .nop) with status := .full }

/-- Tighten the Screws may untap a Cog. -/
def SEA_041_R : CardDef :=
  { prepareAndUntap SEA_041_R_meta mechanologistAttack 4
      (.prim (.untapPermanents .controller { subtypes := [.cog] } 1 true)) with status := .full }

/-- Fire in the Hole may untap a Bow. -/
def SEA_101_R : CardDef :=
  { prepareAndUntap SEA_101_R_meta { subtypes := [.arrow] } 3
      (.prim (.untapPermanents .controller { subtypes := [.bow] } 1 true)) with status := .full }

/-- Regain Composure's next attack untaps the controlling hero only if it hits. -/
def SEA_210_B : CardDef :=
  { WTR.draftCard SEA_210_B_meta [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn,
    .grant (.nextAttack .any)
      (.grantTrigger .onHit none (.prim (.untapHero .controller))) .thisTurn ] }) with status := .full }

/-- Captain's Coat gives a resource after its controller has drawn this turn. -/
def SEA_181 : CardDef :=
  { WTR.draftCard SEA_181_meta [.activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      (some .drewCardThisTurn) true { body := .prim (.gainResource .controller (.const 1)) }]
    with status := .full }

/-- Murderous Rabble adds the revealed top card's pitch to its attack. -/
def SEA_137_B : CardDef :=
  { WTR.draftCard SEA_137_B_meta [.triggered .onAttack false none none {
    body := .bindRevealTopPitch .controller ⟨0⟩
      (.grant .self_ (.addPower (.varVal ⟨0⟩)) .thisChainLink) }] with status := .full }

/-- Riches of Trōpal-Dhani creates Gold when pitched. -/
def SEA_000_Y : CardDef :=
  { WTR.draftCard SEA_000_Y_meta [.triggered .onPitch false none none { body := .prim (.createToken .controller DYN.DYN_243.id 1) }] with status := .full }

/-- Fool's Gold creates Gold when discarded. -/
def SEA_215_Y : CardDef :=
  { WTR.draftCard SEA_215_Y_meta [.triggered .onSelfDiscard false none none { body := .prim (.createToken .controller DYN.DYN_243.id 1) }] with status := .full }

/-- A Pirate ship destroys a permanent of its printed subtype and gains both High Tide bonuses. -/
def destructiveShip (base : CardDef) (kind : Subtype) : CardDef :=
  let blue : CardFilter := { color := some .blue }
  let tide := Condition.zoneCountGe .controller .pitch blue 2
  WTR.draftCard base [
    .triggered .onHitHero false none none {
      body := .destroyPermanentChoice .controller { subtypes := [kind] } false .nop .nop (some .defendingHero) },
    .static_ (some tide) .self_ (.addPower (.const 1)),
    .static_ (some tide) .self_ (.grantKeyword .overpower) ]

/-- HMS Barracuda destroys an ally after hitting a hero. -/
def SEA_134_Y : CardDef := { destructiveShip SEA_134_Y_meta .ally with status := .full }

/-- HMS Kraken destroys an item after hitting a hero. -/
def SEA_135_Y : CardDef := { destructiveShip SEA_135_Y_meta .item with status := .full }

/-- Give No Quarter discounts the next two paid Watery Grave ally cards. -/
def SEA_049_B : CardDef :=
  let cards : CardFilter := { subtypes := [.ally], keywords := [.wateryGrave] }
  { WTR.draftCard SEA_049_B_meta [] (some {
      body := .grant (.nextCardCosts cards 2) (.modifyCost (-3)) .thisTurn }) with status := .full }

/-- A defending card lets its controller privately inspect the top of their deck (CR 8.5.11). -/
def inspectDeckWhenDefending (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none { body := .prim .lookAtOwnDeckTop }]

/-- Helmsman's Peak. -/
def SEA_180 : CardDef := { inspectDeckWhenDefending SEA_180_meta with status := .full }

/-- On the Horizon, red. -/
def SEA_241_R : CardDef := { inspectDeckWhenDefending SEA_241_R_meta with status := .full }

/-- On the Horizon, yellow. -/
def SEA_242_Y : CardDef := { inspectDeckWhenDefending SEA_242_Y_meta with status := .full }

/-- On the Horizon, blue. -/
def SEA_243_B : CardDef := { inspectDeckWhenDefending SEA_243_B_meta with status := .full }

/-- A qualifying Pirate ally attack gets its modifier and an independent Gold reward on hero hit. -/
def pirateAllyFollowup (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  let pirate : ModScope := .nextAttack { supertypes := [.class_ .pirate], subtypes := [.ally] }
  let reward := Effect.prim (.createToken .controller DYN.DYN_243.id 1)
  WTR.draftCard base [] (some { body := .seqL [
    .grant pirate modifier .thisTurn, .grant pirate (.grantTrigger .onHitHero none reward) .thisTurn ] })

/-- Avast Ye! -/
def SEA_056_B : CardDef := { pirateAllyFollowup SEA_056_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Heave Ho! -/
def SEA_057_B : CardDef := { pirateAllyFollowup SEA_057_B_meta (.grantKeyword .overpower) with status := .full }

/-- Yo Ho Ho! -/
def SEA_058_B : CardDef := { pirateAllyFollowup SEA_058_B_meta (.addPower (.const 1)) with status := .full }

/-- Swiftstrike Bracers consumes its source after the hero has played a Nimblism. -/
def SEA_183 : CardDef := { WTR.draftCard SEA_183_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      (some (.cardNamedPlayedThisTurn "Nimblism")) true {
        body := .grant (.nextAttack .any) (.addPower (.const 2)) .thisTurn } ]
    with status := .full }

/-- Quick Clicks gives the hero's next attack Go Again after a Nimblism. -/
def SEA_186 : CardDef := { WTR.draftCard SEA_186_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      (some (.cardNamedPlayedThisTurn "Nimblism")) true {
        body := .grant (.nextAttack .any) (.grantKeyword .goAgain) .thisTurn } ]
    with status := .full }

/-- On a hero hit, Undercover Acquisition steals one of that hero's items. -/
def SEA_249_R : CardDef := { WTR.draftCard SEA_249_R_meta [
    .triggered .onHitHero false none none {
      body := .prim (.transferPermanent .defendingHero .controller { subtypes := [.item] }) } ]
  with status := .full }

/-- Offer the available Watery Grave exchanges during the attack or defense trigger. -/
def rewardWateryGrave (base : CardDef) (event : Trigger) (bonus : ContinuousMod) : CardDef :=
  let watery : CardFilter := { keywords := [.wateryGrave] }
  let reward := Effect.grant .self_ bonus .thisTurn
  let discard := Effect.discardChosen .controller .any watery reward .nop
  let destroy := Effect.destroyDeckTop .controller watery reward
  let body : Effect := .ifThen (.zoneEmpty .controller .hand)
    (.ifThen (.zoneEmpty .controller .deck) .nop (.may destroy .nop))
    (.ifThen (.zoneEmpty .controller .deck) (.may discard .nop) (.chooseOneL [.nop, discard, destroy]))
  WTR.draftCard base [.triggered event false none none { body }]

/-- Washed Up Wave gets extra defense when the discarded or destroyed card has Watery Grave. -/
def SEA_046 : CardDef := { rewardWateryGrave SEA_046_meta .onDefend (.addDefense (.const 2)) with status := .full }

/-- Blood in the Water gets extra defense when the discarded or destroyed card has Watery Grave. -/
def SEA_047_R : CardDef := { rewardWateryGrave SEA_047_R_meta .onDefend (.addDefense (.const 2)) with status := .full }

/-- Angry Bones, red. -/
def SEA_062_R : CardDef := { rewardWateryGrave SEA_062_R_meta .onAttack (.addPower (.const 1)) with status := .full }

/-- Angry Bones, yellow. -/
def SEA_063_Y : CardDef := { rewardWateryGrave SEA_063_Y_meta .onAttack (.addPower (.const 1)) with status := .full }

/-- Angry Bones, blue. -/
def SEA_064_B : CardDef := { rewardWateryGrave SEA_064_B_meta .onAttack (.addPower (.const 1)) with status := .full }

/-- Burly Bones, red. -/
def SEA_065_R : CardDef := { rewardWateryGrave SEA_065_R_meta .onAttack (.grantKeyword .overpower) with status := .full }

/-- Burly Bones, yellow. -/
def SEA_066_Y : CardDef := { rewardWateryGrave SEA_066_Y_meta .onAttack (.grantKeyword .overpower) with status := .full }

/-- Burly Bones, blue. -/
def SEA_067_B : CardDef := { rewardWateryGrave SEA_067_B_meta .onAttack (.grantKeyword .overpower) with status := .full }

/-- Jittery Bones, red. -/
def SEA_068_R : CardDef := { rewardWateryGrave SEA_068_R_meta .onAttack (.grantKeyword .goAgain) with status := .full }

/-- Jittery Bones, yellow. -/
def SEA_069_Y : CardDef := { rewardWateryGrave SEA_069_Y_meta .onAttack (.grantKeyword .goAgain) with status := .full }

/-- Jittery Bones, blue. -/
def SEA_070_B : CardDef := { rewardWateryGrave SEA_070_B_meta .onAttack (.grantKeyword .goAgain) with status := .full }

/-- Restless Bones, red. -/
def SEA_071_R : CardDef := { rewardWateryGrave SEA_071_R_meta .onAttack (.grantKeyword .goAgain) with status := .full }

/-- Restless Bones, yellow. -/
def SEA_072_Y : CardDef := { rewardWateryGrave SEA_072_Y_meta .onAttack (.grantKeyword .goAgain) with status := .full }

/-- Restless Bones, blue. -/
def SEA_073_B : CardDef := { rewardWateryGrave SEA_073_B_meta .onAttack (.grantKeyword .goAgain) with status := .full }

/-- Head Stone can destroy itself at instant speed to destroy its controller's top deck card. -/
def SEA_081 : CardDef := { WTR.draftCard SEA_081_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false { body := .destroyDeckTop .controller .any .nop }]
  with status := .full }

/-- An ally pays the printed resource cost and taps to attack. -/
def pirateAttack (resources : Nat) (goAgain : Bool := false) : Ability :=
  .activated .action false { actionPoints := 1, resources } [{ cost := .tapSource }]
    none goAgain { body := .prim .allyAttack }

/-- Wailer Humperdinck attacks for six resources. -/
def SEA_052_Y : CardDef := { WTR.draftCard SEA_052_Y_meta [pirateAttack 6] with status := .full }

/-- Limpit attacks with Go Again. -/
def SEA_060_Y : CardDef := { WTR.draftCard SEA_060_Y_meta [pirateAttack 1 true] with status := .full }

/-- Barnacle attacks by tapping. -/
def SEA_074_Y : CardDef := { WTR.draftCard SEA_074_Y_meta [pirateAttack 0] with status := .full }

/-- Chowder taps to attack or to gain life at instant speed. -/
def SEA_075_Y : CardDef :=
  { WTR.draftCard SEA_075_Y_meta [
      pirateAttack 0, .activated .instant false {} [{ cost := .tapSource }] none false {
        body := .prim (.gainLife .controller (.const 1)) }] with status := .full }

/-- Cutty Shark can also strengthen the next ally attack. -/
def SEA_076_Y : CardDef :=
  { WTR.draftCard SEA_076_Y_meta [
      pirateAttack 1, .activated .action true { actionPoints := 1, resources := 1 } [] none true {
        body := .grant (.nextAttack { subtypes := [.ally] }) (.addPower (.const 1)) .thisTurn }]
    with status := .full }

/-- Riggermortis attacks for one resource. -/
def SEA_077_Y : CardDef := { WTR.draftCard SEA_077_Y_meta [pirateAttack 1] with status := .full }

/-- Shelly taps to increase the next attack action card used to defend this turn. -/
def SEA_078_Y : CardDef :=
  { WTR.draftCard SEA_078_Y_meta [
      pirateAttack 3, .activated .instant false {} [{ cost := .tapSource }] none false {
        body := .grant (.nextDefend .attackAction) (.addDefense (.const 1)) .thisTurn }]
    with status := .full }

/-- Swabbie attacks for two resources. -/
def SEA_079_Y : CardDef := { WTR.draftCard SEA_079_Y_meta [pirateAttack 2] with status := .full }

/-- Oysten creates one Gold when it dies. -/
def SEA_263_Y : CardDef :=
  { WTR.draftCard SEA_263_Y_meta [
      pirateAttack 0, .triggered .onDeath false none none {
        body := .prim (.createToken .controller DYN.DYN_243.id 1) }] with status := .full }

/-- Sawbones protects its hero or one Pirate with the same one-use prevention. -/
def SEA_264_Y : CardDef :=
  let pirate : CardFilter := { supertypes := [.class_ .pirate] }
  { WTR.draftCard SEA_264_Y_meta [
      pirateAttack 1, .activated .instant false {} [{ cost := .tapSource }] none false {
        body := .prim (.preventDamageOnce .controller (.const 1)
          (additionalLivingRecipients := some pirate)) }] with status := .full }

/-- An amulet destroys itself before resolving the indicated effect. -/
def wateryAmulet (base : CardDef) (body : Effect) (action : Bool := false) : CardDef :=
  WTR.draftCard base [ .activated (if action then .action else .instant) false
    { actionPoints := if action then 1 else 0 } [{ cost := .destroySelf }] none action { body } ]

/-- Amethyst Amulet strengthens the next attack of any kind. -/
def SEA_189_B : CardDef :=
  { wateryAmulet SEA_189_B_meta
      (.grant (.nextAttack .any) (.addPower (.const 2)) .thisTurn) with status := .full }

/-- Diamond Amulet grants one action point. -/
def SEA_190_B : CardDef :=
  { wateryAmulet SEA_190_B_meta (.prim (.gainAP .controller (.const 1))) with status := .full }

/-- Opal Amulet opts two. -/
def SEA_192_B : CardDef :=
  { wateryAmulet SEA_192_B_meta (.prim (.opt .controller 2)) with status := .full }

/-- Pounamu Amulet gains two life and has Go Again. -/
def SEA_195_B : CardDef :=
  { wateryAmulet SEA_195_B_meta (.prim (.gainLife .controller (.const 2))) true with status := .full }

/-- Ruby Amulet grants two resources. -/
def SEA_196_B : CardDef :=
  { wateryAmulet SEA_196_B_meta (.prim (.gainResource .controller (.const 2))) with status := .full }

/-- Sapphire Amulet increases the user's hero's Intellect this turn. -/
def SEA_197_B : CardDef :=
  { wateryAmulet SEA_197_B_meta (.grant (.hero .controller) (.addIntellect 1) .thisTurn) true with status := .full }

/-- Goldkiss Rum grants Go Again to the next action and can keep a non-Pirate hero tapped. -/
def SEA_245 : CardDef :=
  { WTR.draftCard SEA_245_meta [
      .activated .instant false {} [{ cost := .tapHero }, { cost := .destroySelf }] none false {
        body := .seqL [
          .grant (.player .controller) .nextActionGoAgain .thisTurn,
          .grant (.hero .controller) (.cantUntapUnless (.class_ .pirate)) .thisTurn ] }]
    with status := .full }

/-- Sea Legs creates a Goldkiss Rum token when discarded. -/
def SEA_187_Y : CardDef :=
  { WTR.draftCard SEA_187_Y_meta [.triggered .onSelfDiscard false none none {
      body := .prim (.createToken .controller SEA_245.id 1) }] with status := .full }

/-- The first attack gets Go Again, and gets extra power only if its color matches. -/
def flyingHigh (base : CardDef) (color : ColorStrip) : CardDef :=
  let matching := Condition.attackMatchesAtStart { color := some color }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack .any) (.grantKeyword .goAgain) .thisTurn,
    .grant (.nextAttack .any) (.conditionalPower matching 1) .thisTurn ] })

/-- Flying High, red. -/
def SEA_206_R : CardDef := { flyingHigh SEA_206_R_meta .red with status := .full }

/-- Flying High, yellow. -/
def SEA_207_Y : CardDef := { flyingHigh SEA_207_Y_meta .yellow with status := .full }

/-- Flying High, blue. -/
def SEA_208_B : CardDef := { flyingHigh SEA_208_B_meta .blue with status := .full }

/-- Hammerhead strengthens the next arrow and grants Overpower to a Harpoon. -/
def SEA_084 : CardDef :=
  let arrow := ModScope.nextAttack { types := [.action], subtypes := [.attack, .arrow] }
  let harpoon := Condition.attackMatchesAtStart { nameContains := some "Harpoon" }
  { WTR.draftCard SEA_084_meta [
    .activated .action false { actionPoints := 1, resources := 4 } [{ cost := .tapSource }] none true {
      body := .seqL [
        .grant arrow (.addPower (.const 4)) .thisTurn,
        .grant arrow (.conditionalKeyword harpoon .overpower) .thisTurn ] }
    ] with status := .full }

/-- Gold Hunter Lightsail checks the opponent's Gold when its attack trigger resolves. -/
def SEA_162_Y : CardDef :=
  { WTR.draftCard SEA_162_Y_meta [.triggered .onAttack false none none {
      body := .ifThen .lessGoldThanOpponent (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) .nop }]
    with status := .full }

/-- Gold Hunter Longboat gets two power while an opponent controls more Gold. -/
def SEA_163_Y : CardDef :=
  { WTR.draftCard SEA_163_Y_meta [
      .static_ (some .lessGoldThanOpponent) .self_ (.addPower (.const 2)) ] with status := .full }

/-- Gold Hunter Marauder gets Overpower while an opponent controls more Gold. -/
def SEA_164_Y : CardDef :=
  { WTR.draftCard SEA_164_Y_meta [
      .static_ (some .lessGoldThanOpponent) .self_ (.grantKeyword .overpower) ] with status := .full }

/-- Gold Hunter Ketch pays two fewer resources when an opponent controls more Gold. -/
def SEA_165_Y : CardDef :=
  { WTR.draftCard SEA_165_Y_meta [
      .static_ (some .lessGoldThanOpponent) .self_ (.modifyCost (-2)) ] with status := .full }

/-- Copper Cog has the same upkeep choice as Golden Cog, with two starting steam counters. -/
def SEA_021_B : CardDef :=
  { SEA_021_B_meta with
    front := { SEA_021_B_meta.front with
      entryCounters := [(.steam, 2)], abilities := SEA_042.front.abilities }
    status := .full }

/-- Gold the Tip prepares an arrow and checks for a currently face-up yellow arrow in arsenal. -/
def SEA_088_Y : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  let yellow := { arrow with color := some .yellow }
  { WTR.draftCard SEA_088_Y_meta [] (some { body := .seqL [
    .grant (.nextAttack arrow) (.addPower (.const 3)) .thisTurn,
    .ifThen (.faceUpArsenalCardMatches yellow) (.prim (.createToken .controller DYN.DYN_243.id 1)) .nop ] })
    with status := .full }

/-- Turn a graveyard card face down and create Gold if it was yellow. -/
def concealGraveyardForGold (optional : Bool) : Effect :=
  .prim (.concealPublicCards (.choose {
    scope := .graveyard none, optional, reward := some ({ color := some .yellow }, DYN.DYN_243.id) }))

/-- Sunken Treasure can choose a public card from any graveyard when it defends. -/
def SEA_133_B : CardDef :=
  { WTR.draftCard SEA_133_B_meta [.triggered .onDefend false none none {
    body := concealGraveyardForGold true }] with status := .full }

/-- Sea Floor Salvage conceals a card from any graveyard if able. -/
def SEA_146_B : CardDef :=
  { WTR.draftCard SEA_146_B_meta [] (some { body := concealGraveyardForGold false }) with status := .full }

/-- Scrub the Deck makes Gold if the destroyed top card was yellow. -/
def SEA_147_B : CardDef :=
  { WTR.draftCard SEA_147_B_meta [] (some {
    targets := [{ kind := .hero }]
    body := .destroyDeckTop (.ownerOfSlot 0) { color := some .yellow }
      (.prim (.createToken .controller DYN.DYN_243.id 1)) }) with status := .full }

/-- The Bandana discards and destroys itself before putting a blue card on the bottom. -/
def SEA_179 : CardDef :=
  { WTR.draftCard SEA_179_meta [
    .activated .action false {} [{ cost := .discardChoice .any 1 }, { cost := .destroySelf }] none true {
      body := .prim (.putGraveyardCardOnDeck .controller { color := some .blue } true false) } ]
    with status := .full }

/-- Discard another card to improve this defending card for the rest of the turn. -/
def rallyCoastGuard (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .activated .instant true {} [{ cost := .discardChoice .any 1 }] (some .sourceDefending) false {
      body := .grant .self_ (.addDefense (.const 3)) .thisTurn } ]

/-- Rally the Coast Guard, red. -/
def SEA_223_R : CardDef := { rallyCoastGuard SEA_223_R_meta with status := .full }

/-- Rally the Coast Guard, yellow. -/
def SEA_224_Y : CardDef := { rallyCoastGuard SEA_224_Y_meta with status := .full }

/-- Rally the Coast Guard, blue. -/
def SEA_225_B : CardDef := { rallyCoastGuard SEA_225_B_meta with status := .full }

/-- Rust Belt taps a controlled Cog and destroys itself to generate a resource. -/
def SEA_009 : CardDef :=
  { WTR.draftCard SEA_009_meta [.activated .instant false {}
    [{ cost := .setPermanentTapped { subtypes := [.cog] } true }, { cost := .destroySelf }]
    none false { body := .prim (.gainResource .controller (.const 1)) }] with status := .full }

/-- Tap one controlled Cog for a choice of attack modifier. -/
def cogPoweredFlight (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant true {}
    [{ cost := .setPermanentTapped { subtypes := [.cog] } true }]
    none false { body := WTR.powerOrGoAgain 1 }]

/-- Cloud Skiff, red. -/
def SEA_024_R : CardDef := { cogPoweredFlight SEA_024_R_meta with status := .full }

/-- Cloud Skiff, yellow. -/
def SEA_025_Y : CardDef := { cogPoweredFlight SEA_025_Y_meta with status := .full }

/-- Cloud Skiff, blue. -/
def SEA_026_B : CardDef := { cogPoweredFlight SEA_026_B_meta with status := .full }

/-- Sky Skimmer, red. -/
def SEA_027_R : CardDef := { cogPoweredFlight SEA_027_R_meta with status := .full }

/-- Sky Skimmer, yellow. -/
def SEA_028_Y : CardDef := { cogPoweredFlight SEA_028_Y_meta with status := .full }

/-- Sky Skimmer, blue. -/
def SEA_029_B : CardDef := { cogPoweredFlight SEA_029_B_meta with status := .full }

/-- The player may tap a Cog after the hit and can tap a Cog twice per turn to strengthen the attack. -/
def cogShip (base : CardDef) (reward : Effect) : CardDef :=
  let cog : CardFilter := { subtypes := [.cog] }
  let card := WTR.draftCard base [
    .triggered .onHitHero false none none { body := .mayTapPermanent cog reward },
    .activated .instant false {} [{ cost := .setPermanentTapped cog true }] none false {
      body := .grant .self_ (.addPower (.const 1)) .thisChainLink } ]
  { card with front := { card.front with activationLimits := [(1, 2)] } }

/-- A Steamboat's hit can generate one steam counter on a controlled Cog. -/
def steamboat (base : CardDef) : CardDef :=
  cogShip base (.prim (.addCounterToControlledPermanent { subtypes := [.cog] } .steam 1))

/-- A Zeppelin's hit can generate a Golden Cog. -/
def zeppelin (base : CardDef) : CardDef :=
  cogShip base (.prim (.createToken .controller SEA_042.id 1))

/-- Cloud City Steamboat, red. -/
def SEA_015_R : CardDef := { steamboat SEA_015_R_meta with status := .full }

/-- Cloud City Steamboat, yellow. -/
def SEA_016_Y : CardDef := { steamboat SEA_016_Y_meta with status := .full }

/-- Cloud City Steamboat, blue. -/
def SEA_017_B : CardDef := { steamboat SEA_017_B_meta with status := .full }

/-- Cogwerx Zeppelin, red. -/
def SEA_018_R : CardDef := { zeppelin SEA_018_R_meta with status := .full }

/-- Cogwerx Zeppelin, yellow. -/
def SEA_019_Y : CardDef := { zeppelin SEA_019_Y_meta with status := .full }

/-- Cogwerx Zeppelin, blue. -/
def SEA_020_B : CardDef := { zeppelin SEA_020_B_meta with status := .full }

/-- Pinion Sentry can tap a Cog to create a Golden Cog. -/
def SEA_023_B : CardDef :=
  { WTR.draftCard SEA_023_B_meta [.triggered .onDefend false none none {
    body := .mayTapPermanent { subtypes := [.cog] } (.prim (.createToken .controller SEA_042.id 1)) }]
    with status := .full }

/-- Tap a controlled Ally on resolution, applying the modifier only when the player does so. -/
def crewModifier (base : CardDef) (trigger : Trigger) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.triggered trigger false none none {
    body := .mayTapPermanent { subtypes := [.ally] } (.grant .self_ modifier .thisChainLink) }]

/-- Board the Ship can tap an Ally to gain Overpower. -/
def SEA_053_R : CardDef := { crewModifier SEA_053_R_meta .onAttack (.grantKeyword .overpower) with status := .full }

/-- Paddle Faster can tap an Ally to gain Go Again. -/
def SEA_054_R : CardDef := { crewModifier SEA_054_R_meta .onAttack (.grantKeyword .goAgain) with status := .full }

/-- Hoist 'Em Up can tap an Ally to gain defense when defending. -/
def SEA_055_R : CardDef := { crewModifier SEA_055_R_meta .onDefend (.addDefense (.const 1)) with status := .full }

/-- Jolly Bludger uses its Cogs to gain power and steals Items for damage dealt to heroes. -/
def SEA_005_Y : CardDef :=
  let cog : CardFilter := { subtypes := [.cog] }
  let card := WTR.draftCard SEA_005_Y_meta [
    .triggered .onAttack false none none {
      body := .mayTapPermanent cog (.grant .self_ (.grantKeyword .overpower) .thisChainLink) },
    .triggered (.onDealDamage 1 true) false none none {
      body := .prim (.permanentControl (.stealItems .defendingHero)) },
    .activated .instant false {} [{ cost := .setPermanentTapped cog true }] (some .sourceAttacking)
      false { body := .grant .self_ (.addPower (.const 1)) .thisCombatChain } ]
  { card with front := { card.front with activationLimits := [(2, 3)] }, status := .full }

/-- The Blunderbuss can tap a Cog to prepare its own next attack. -/
def SEA_006 : CardDef :=
  { WTR.draftCard SEA_006_meta [
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .tapSource }]
      none false { body := .prim .weaponAttack },
    .activated .instant false {} [{ cost := .setPermanentTapped { subtypes := [.cog] } true }]
      none false { body := .grant .nextSourceWeaponAttack (.grantKeyword .goAgain) .thisTurn } ]
    with status := .full }

/-- Spitfire taps itself and one Cog to attack, then offers another Cog for more power. -/
def SEA_007 : CardDef :=
  let cog : CardFilter := { subtypes := [.cog] }
  { WTR.draftCard SEA_007_meta [
    .activated .action false { actionPoints := 1 }
      [{ cost := .tapSource }, { cost := .setPermanentTapped cog true }]
      none false { body := .prim (.arenaAttack .gun) },
    .triggered .onAttack false none none {
      body := .mayTapPermanent cog (.grant (.obj .currentAttack) (.addPower (.const 1)) .thisChainLink) } ]
    with status := .full }

/-- Palantir requires an equipment defender and destroys a defending card on its third activation. -/
def SEA_012_R : CardDef :=
  let cog : CardFilter := { subtypes := [.cog] }
  let card := WTR.draftCard SEA_012_R_meta [
    .static_ none .self_ .requireEquipmentDefense,
    .activated .instant false {} [{ cost := .setPermanentTapped cog true }] (some .sourceAttacking) false {
      body := .seqL [
        .grant .self_ (.addPower (.const 1)) .thisCombatChain,
        .ifThen (.activationUseOrdinal 3) (.prim (.destroyCards .controller .defendingCard)) .nop ] } ]
  { card with front := { card.front with activationLimits := [(1, 3)] }, status := .full }

/-- Cog in the Machine can recycle itself by tapping a Cog after creating two. -/
def SEA_013_R : CardDef :=
  { WTR.draftCard SEA_013_R_meta [] (some { body := .seqL [
    .prim (.createToken .controller SEA_042.id 2),
    .mayTapPermanent { subtypes := [.cog] } (.prim (.moveCard .self_ .deck .bottom true)) ] })
    with status := .full }

/-- HMS Marlin gains both High Tide modifiers and destroys the hit hero's top card. -/
def SEA_136_Y : CardDef :=
  let power := (highTide SEA_136_Y_meta (.addPower (.const 1))).front.abilities
  let overwhelm := (highTide SEA_136_Y_meta (.grantKeyword .overpower)).front.abilities
  { WTR.draftCard SEA_136_Y_meta (power ++ overwhelm ++ [
    .triggered .onHitHero false none none {
      body := .prim (.destroyCards .defendingHero (.deckTop 1)) } ]) with status := .full }

/-- Portside Exchange draws after discarding and creates a Gold if the discarded card was yellow. -/
def SEA_145_B : CardDef :=
  let draw := Effect.prim (.draw .controller (.const 1))
  let gold := Effect.prim (.createToken .controller DYN.DYN_243.id 1)
  let exchange := Effect.discardChosen .controller .any { color := some .yellow } (.seqL [draw, gold]) draw
  { WTR.draftCard SEA_145_B_meta [] (some {
    body := .ifThen (.zoneEmpty .controller .hand) draw exchange })
    with status := .full }

/-- Throw Caution to the Wind prevents damage from one event based on the revealed pitch value. -/
def SEA_150_B : CardDef :=
  { WTR.draftCard SEA_150_B_meta [] (some {
    body := .bindRevealTopPitch .controller ⟨0⟩
      (.prim (.preventDamageOnce .controller (.varVal ⟨0⟩) none none)) }) with status := .full }

/-- Blow for a Blow can have Go Again and declares a living target when it hits. -/
def SEA_216_R : CardDef :=
  let base := WTR.scarForAScar SEA_216_R_meta
  { base with
    front := { base.front with abilities := base.front.abilities ++ [
      .triggered .onHit false none none {
        targets := [{ kind := .livingCard }]
        body := .prim (.dealDamageToLiving .physical (.slot 0) (.const 1)) } ] }
    status := .full }

/-- Dead Threads generates a resource after an Ally has entered the controller's graveyard. -/
def SEA_080 : CardDef :=
  { WTR.draftCard SEA_080_meta [.activated .instant false {} [{ cost := .tapSource }]
    (some .allyEnteredGraveyardThisTurn) false { body := .prim (.gainResource .controller (.const 1)) }]
    with status := .full }

/-- Look at the deck top and optionally load an Arrow with a specific modifier until end of turn. -/
def loadTopArrow (base : CardDef) (bonus : ArsenalEntryBonus) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.lookAtDeckTop .controller (.mayLoadArrow bonus)) })

/-- Hook gives the loaded Arrow one power. -/
def SEA_103_B : CardDef := { loadTopArrow SEA_103_B_meta (.power 1) with status := .full }

/-- Line gives the loaded Arrow Go Again. -/
def SEA_104_B : CardDef := { loadTopArrow SEA_104_B_meta (.keyword .goAgain) with status := .full }

/-- Barbed Barrage can pay for one additional recipient of the same attack. -/
def SEA_098_R : CardDef :=
  { WTR.draftCard SEA_098_R_meta [] (some {
      body := .nop, additionalAttackTargets := 1
      extraCosts := [{ cost := .payResources 3, optional := true }] })
    with status := .full }

/-- Sinker gives the loaded Arrow Overpower. -/
def SEA_105_B : CardDef := { loadTopArrow SEA_105_B_meta (.keyword .overpower) with status := .full }

/-- Scouting Shot offers a private look when it is placed into arsenal face up. -/
def SEA_109_R : CardDef :=
  { WTR.draftCard SEA_109_R_meta [.triggered .onPlacedFaceUpIntoArsenal false none none {
    body := .may (.prim .lookAtOwnDeckTop) .nop }] with status := .full }

/-- Kelpie can pay to tap a declared Hero or Ally instead of using its own attack. -/
def SEA_059_Y : CardDef :=
  { WTR.draftCard SEA_059_Y_meta [pirateAttack 0,
    .activated .action false { actionPoints := 1, resources := 1 } [{ cost := .tapSource }] none true {
      targets := [{ kind := .livingCard }]
      body := .prim (.tapCards (.selected (.slot 0) true)) } ] with status := .full }

/-- Drop the Anchor strengthens the next Arrow and taps the hit hero and their Allies. -/
def SEA_100_R : CardDef :=
  let next := ModScope.nextAttack { subtypes := [.arrow] }
  let tap := Effect.prim (.tapCards (.heroesAndAllies (some .defendingHero)))
  { WTR.draftCard SEA_100_R_meta [] (some { body := .seqL [
    .grant next (.addPower (.const 3)) .thisTurn,
    .grant next (.grantTrigger .onHitHero none tap) .thisTurn ] }) with status := .full }

/-- Declare an optional living target when the Arrow enters arsenal face up. -/
def tapFromArsenal (base : CardDef) (filter : CardFilter) : CardDef :=
  WTR.draftCard base [.triggered .onPlacedFaceUpIntoArsenal false none none {
    targets := [{ kind := .livingCard, filter, minCount := 0 }]
    body := .prim (.tapCards (.selected (.slot 0) true)) }]

/-- Entangling Shot can tap a declared Hero. -/
def SEA_107_R : CardDef := { tapFromArsenal SEA_107_R_meta { types := [.hero] } with status := .full }

/-- Nettling Shot can tap a declared Ally. -/
def SEA_108_R : CardDef := { tapFromArsenal SEA_108_R_meta { subtypes := [.ally] } with status := .full }

/-- Onyx Amulet taps each Hero and Ally at the same time. -/
def SEA_191_B : CardDef :=
  { wateryAmulet SEA_191_B_meta (.prim (.tapCards (.heroesAndAllies))) true with status := .full }

/-- Pearl Amulet untaps the public permanent declared when the ability is activated. -/
def SEA_193_B : CardDef :=
  { WTR.draftCard SEA_193_B_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
      targets := [{ kind := .anyPermanent }]
      body := .prim (.tapCards (.selected (.slot 0) false)) } ] with status := .full }

/-- A Harpoon makes the hit hero reveal one card. A paid Cannon activation transfers the choice. -/
def goFish (base : CardDef) (filter : CardFilter) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .prim (.revealHandSubset .defendingHero 1 false
      (.discardMatchingAfterCannon filter DYN.DYN_243.id)) }]

/-- King Kraken Harpoon catches non-attack actions. -/
def SEA_085_R : CardDef :=
  { goFish SEA_085_R_meta { types := [.action], excludeSubtypes := [.attack] } with status := .full }

/-- King Shark Harpoon catches attack actions. -/
def SEA_086_R : CardDef := { goFish SEA_086_R_meta .attackAction with status := .full }

/-- Blue Fin Harpoon catches blue cards. -/
def SEA_089_B : CardDef := { goFish SEA_089_B_meta { color := some .blue } with status := .full }

/-- Red Fin Harpoon catches red cards. -/
def SEA_090_B : CardDef := { goFish SEA_090_B_meta { color := some .red } with status := .full }

/-- Yellow Fin Harpoon catches yellow cards. -/
def SEA_091_B : CardDef := { goFish SEA_091_B_meta { color := some .yellow } with status := .full }

/-- Tip the Barkeep creates rum, then offers an optional Gold gift to another hero. -/
def SEA_132_B : CardDef :=
  { WTR.draftCard SEA_132_B_meta [] (some { body := .seqL [
      .prim (.createToken .controller SEA_245.id 1), .prim (.permanentControl (.giveGold))] })
    with status := .full }

/-- Mutiny takes Gold from each eligible hero and rewards a successful transfer. -/
def mutiny (base : CardDef) (bonus : GoldRaidReward) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.permanentControl (.raidGold bonus)) })

/-- Mutiny on the Battalion Barque strengthens the next attack by two. -/
def SEA_176_B : CardDef := { mutiny SEA_176_B_meta (.power 2) with status := .full }

/-- Mutiny on the Nimbus Sovereign grants Overpower to the next attack. -/
def SEA_177_B : CardDef := { mutiny SEA_177_B_meta (.keyword .overpower) with status := .full }

/-- Mutiny on the Swiftwater grants Go Again to the next attack. -/
def SEA_178_B : CardDef := { mutiny SEA_178_B_meta (.keyword .goAgain) with status := .full }

/-- The hero hit by this attack chooses between transferring Gold and taking damage. -/
def moneyOrYourLife (base : CardDef) : CardDef :=
  WTR.draftCard base [ .triggered .onHitHero false none none {
    body := .prim (.permanentControl (.demandGold .defendingHero 2)) } ]

/-- Money or Your Life?, red. -/
def SEA_203_R : CardDef := { moneyOrYourLife SEA_203_R_meta with status := .full }

/-- Money or Your Life?, yellow. -/
def SEA_204_Y : CardDef := { moneyOrYourLife SEA_204_Y_meta with status := .full }

/-- Money or Your Life?, blue. -/
def SEA_205_B : CardDef := { moneyOrYourLife SEA_205_B_meta with status := .full }

/-- Chum can attack or compel opposing attacks to target this Ally until the turn ends. -/
def SEA_050_Y : CardDef :=
  let watery : CardFilter := { keywords := [.wateryGrave] }
  { WTR.draftCard SEA_050_Y_meta [
    pirateAttack 0,
    .activated .instant false {} [{ cost := .tapSource }, { cost := .discardChoice watery 1 }]
      none false { body := .grant .self_ .mustBeAttackTarget .thisTurn } ] with status := .full }

/-- Moray le Fay can attack or pay to place a power counter on a declared Ally. -/
def SEA_051_Y : CardDef :=
  { WTR.draftCard SEA_051_Y_meta [
      pirateAttack 0,
      .activated .instant false { resources := 1 } [{ cost := .tapSource }] none false {
        targets := [{ kind := .livingCard, filter := { subtypes := [.ally] } }]
        body := .prim (.addCounter (.slot 0) .plusOnePower (.const 1)) } ] with status := .full }

/-- Big Game Trophy Shot strengthens the next arrow, with a hit reward only for a Harpoon. -/
def SEA_087_Y : CardDef :=
  let arrow := ModScope.nextAttack { subtypes := [.arrow] }
  let harpoon := Condition.attackMatchesAtStart { nameContains := some "Harpoon" }
  let gold := Effect.prim (.createToken .controller DYN.DYN_243.id 1)
  { WTR.draftCard SEA_087_Y_meta [] (some { body := .seqL [
      .grant arrow (.addPower (.const 4)) .thisTurn,
      .grant arrow (.grantTrigger .onHitHero (some harpoon) gold) .thisTurn,
      .prim (.draw .controller (.const 1)),
      .prim (.discardChoice .controller .any (.const 1)) ] }) with status := .full }

/-- Platinum Amulet gives the chosen defending card one defense for the turn. -/
def SEA_194_B : CardDef :=
  { WTR.draftCard SEA_194_B_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      targets := [{ kind := .cardDefendingAttack .any }]
      body := .grant (.obj (.slot 0)) (.addDefense (.const 1)) .thisTurn } ] with status := .full }

/-- Bam Bam can destroy an item itself or give the same hit trigger to club attacks this turn. -/
def SEA_250_Y : CardDef :=
  let clubs := ModScope.allAttacks { CardFilter.weaponAttack with subtypes := [.club] }
  let smash := Effect.destroyPermanentChoice .controller { subtypes := [.item] }
    false .nop .nop (some .defendingHero)
  { WTR.draftCard SEA_250_Y_meta [
      .triggered .onHitHero false none none { body := smash },
      .activated .instant false {} [{ cost := .discardSelf }] none false {
        body := .grant clubs (.grantTrigger .onHitHero none smash) .thisTurn } ] with status := .full }

/-- True when this controller has gone the turn without creating or stealing Gold. -/
def withoutGoldThisTurn : Condition :=
  .not_ (.or_ (.createdObjectThisTurn DYN.DYN_243.id) .stoleGoldThisTurn)

/-- Gold-Baited Hook prepares a Pirate hit and breaks at end phase without Gold activity. -/
def SEA_125 : CardDef :=
  let pirate := ModScope.nextAttack { supertypes := [.class_ .pirate] }
  let loot := Effect.prim (.permanentControl (.stealGold .defendingHero (some DYN.DYN_243.id)))
  { WTR.draftCard SEA_125_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .tapSource }] none true {
      body := .grant pirate (.grantTrigger .onHitHero none loot) .thisTurn },
    .triggered .onStartOfEndPhase false none (some withoutGoldThisTurn) {
      body := .prim (.destroy .self_) } ] with status := .full }

/-- Loan Shark creates two Gold and demands a discard or life from a debtor without Gold activity. -/
def SEA_131_Y : CardDef :=
  let lose := Effect.prim (.loseLife .controller (.const 2))
  let discard := Effect.prim (.discardChoice .controller .any (.const 1))
  let debt := Effect.ifThen (.zoneEmpty .controller .hand) lose (.chooseOneL [lose, discard])
  { WTR.draftCard SEA_131_Y_meta [
    .triggered .onEnterArena false none none { body := .prim (.createToken .controller DYN.DYN_243.id 2) },
    .triggered .onStartOfEndPhase false none (some withoutGoldThisTurn) {
      body := .seqL [.prim (.destroy .self_), debt] } ] with status := .full }

/-- Light Fingers lets a defending Thief steal Gold from the declared attack's hero. -/
def SEA_184 : CardDef :=
  { WTR.draftCard SEA_184_meta [
    .triggered .onDefend false none (some (.activeDefenderSupertype (.class_ .thief))) {
      body := .prim (.permanentControl (.stealGold .attackingHero)) } ] with status := .full }

/-- Scooba trades a chosen public yellow graveyard card for a Gold when it attacks. -/
def SEA_061_Y : CardDef :=
  { WTR.draftCard SEA_061_Y_meta [
    pirateAttack 3,
    .triggered .onAttack false none none {
      body := .prim (.putFromAnyGraveyardOnBottom { color := some .yellow } true (some DYN.DYN_243.id)) } ]
    with status := .full }

/-- Goldfin Harpoon leaves the game whenever it would enter a graveyard. -/
def SEA_093 : CardDef :=
  { WTR.draftCard SEA_093_meta [
    .static_ none .self_ .removeSelfInsteadOfGraveyard ] with status := .full }

/-- Shifting Tides pitches the deck top, cycling itself after a blue pitch and expiring otherwise. -/
def SEA_148_B : CardDef :=
  { WTR.draftCard SEA_148_B_meta [.triggered .onStartOfTurn false none none {
    body := .prim (.revealDeckTop (.pitchAndKeepSource .blue)) }] with status := .full }

/-- Midas Touch destroys a declared Ally and awards Gold equal to its cost to its controller. -/
def SEA_188_Y : CardDef :=
  { WTR.draftCard SEA_188_Y_meta [] (some {
    targets := [{ kind := .livingCard, filter := { subtypes := [.ally] } }]
    body := .prim (.destroyCards .controller (.allyAtCost (.slot 0) DYN.DYN_243.id)) }) with status := .full }

/-- A hero activation that taps and destroys one controlled Gold as an atomic payment. -/
def spendGoldAction (body : Effect) (goAgain : Bool) : Ability :=
  .activated .action false { actionPoints := 1 }
    [{ cost := .tapSource }, { cost := .destroyPermanent .gold 1 }] none goAgain { body }

/-- Puffin creates Golden Cogs and draws on the second Crank each turn. -/
def puffin (base : CardDef) : CardDef :=
  WTR.draftCard base [
    spendGoldAction (.prim (.createToken .controller SEA_042.id 1)) false,
    .triggered (.onCranked 2) false none none { body := .prim (.draw .controller (.const 1)) } ]

/-- Puffin, Hightail. -/
def SEA_001 : CardDef := { puffin SEA_001_meta with status := .full }

/-- Puffin. -/
def SEA_002 : CardDef := { puffin SEA_002_meta with status := .full }

/-- Marlynn creates a Goldfin Harpoon and offers a face-up arrow load for each eligible draw. -/
def marlynn (base : CardDef) : CardDef :=
  WTR.draftCard base [
    spendGoldAction (.prim (.createCard .controller SEA_093.id (.const 1) .hand)) true,
    .triggered .onDrawDuringOwnActionPhase false none none {
      body := .prim (.putHandArsenal .controller { subtypes := [.arrow] } false) } ]

/-- Marlynn, Treasure Hunter. -/
def SEA_082 : CardDef := { marlynn SEA_082_meta with status := .full }

/-- Marlynn. -/
def SEA_083 : CardDef := { marlynn SEA_083_meta with status := .full }

/-- Scurv creates rum and gains a resource whenever a paid activation comes from Goldkiss Rum. -/
def SEA_123 : CardDef :=
  { WTR.draftCard SEA_123_meta [
    spendGoldAction (.prim (.createToken .controller SEA_245.id 1)) true,
    .triggered (.onActivateAbilityFrom { nameIn := ["Goldkiss Rum"] }) false none none {
      body := .prim (.gainResource .controller (.const 1)) } ] with status := .full }

/-- Gravy Bones spends Gold to draw and discard, and can play Watery Grave cards after a blue entry. -/
def gravyBones (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ (.playWateryGraveAfterColor .blue),
    .activated .instant false {} [{ cost := .tapSource }, { cost := .destroyPermanent .gold 1 }] none false {
      body := .seqL [
        .prim (.draw .controller (.const 1)), .prim (.discardChoice .controller .any (.const 1)) ] } ]

/-- Gravy Bones, Shipwrecked Looter. -/
def SEA_043 : CardDef := { gravyBones SEA_043_meta with status := .full }

/-- Gravy Bones. -/
def SEA_044 : CardDef := { gravyBones SEA_044_meta with status := .full }

/-- Compass of Sunken Depths looks at the deck top and grants Go Again to the first Watery Grave play. -/
def SEA_045 : CardDef :=
  { WTR.draftCard SEA_045_meta [
    .activated .instant false {} [{ cost := .tapSource }] none false {
      body := .prim .lookAtOwnDeckTop },
    .static_ none .self_ .firstWateryGravePlayGoAgain ] with status := .full }

/-- Cogwerx Dovetail untaps controlled Cogs on a hero hit and offers three paid attack bonuses. -/
def SEA_011_R : CardDef :=
  let cogs : CardFilter := { subtypes := [.cog] }
  let card := WTR.draftCard SEA_011_R_meta [
    .triggered .onHitHero false none none {
      body := .prim (.tapCards (.controlledPermanents .controller cogs false)) },
    .activated .instant false {} [{ cost := .setPermanentTapped cogs true }] none false {
      body := WTR.powerOrGoAgain 1 } ]
  { card with front := { card.front with activationLimits := [(1, 3)] }, status := .full }

/-- Cogwerx Workshop creates a Golden Cog, then adds steam to up to two distinct Cogs. -/
def SEA_014_B : CardDef :=
  { WTR.draftCard SEA_014_B_meta [] (some { body := .seqL [
      .prim (.createToken .controller SEA_042.id 1),
      .prim (.addCounterToControlledPermanent { subtypes := [.cog] } .steam 1
        (optional := true) (maximum := 2)) ] }) with status := .full }

/-- Chart the High Seas offers a blue pitch from the private deck prefix and rewards yellow entries. -/
def SEA_048_B : CardDef :=
  { WTR.draftCard SEA_048_B_meta [] (some {
      body := .prim (.lookAtDeckTop .controller (.pitchFromPrefix 2 { color := some .blue }
        ({ color := some .yellow }, DYN.DYN_243.id))) }) with status := .full }

/-- Return Fire banishes an arrow on defense and loads that card at the next own start phase. -/
def SEA_099_R : CardDef :=
  { WTR.draftCard SEA_099_R_meta [.triggered .onDefend false none none {
      body := .prim (.arsenalEffect (.banishToLoadNextTurn { subtypes := [.arrow] } (.power 3))) }]
    with status := .full }

/-- Arcane Compliance restricts arcane damage increases on the chosen action card. -/
def SEA_261_B : CardDef :=
  { WTR.draftCard SEA_261_B_meta [] (some {
      targets := [{ kind := .stackCard, filter := { types := [.action] } }]
      requiresValidObjectTarget := true
      body := .grant (.obj (.slot 0)) .denyArcaneDamageIncreases .thisTurn })
    with status := .full }

/-- The shared macro is installed by the High Seas limited format. -/
def SEA_247 : CardDef := { SEA_247_meta with status := .full }

/-- Divvy Up turns part or all of Treasure Island's gold into Gold tokens. -/
def SEA_144_B : CardDef := { WTR.draftCard SEA_144_B_meta [] (some {
  body := .prim (.treasureIsland .divvyUp) }) with status := .full }

/-- Lost in Transit allows its defender to take one counter from Treasure Island. -/
def SEA_151_Y : CardDef := { WTR.draftCard SEA_151_Y_meta [
  .triggered .onDefend false none none { body := .prim (.treasureIsland (.takeOne false)) } ]
  with status := .full }

/-- The expeditions can place an additional counter when they attack. -/
def expedition (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttack false none none { body := .prim (.treasureIsland (.addGold true)) } ]

/-- Expedition to Azuro Keys. -/
def SEA_155_R : CardDef := { expedition SEA_155_R_meta with status := .full }
/-- Expedition to Blackwater Strait. -/
def SEA_156_R : CardDef := { expedition SEA_156_R_meta with status := .full }
/-- Expedition to Dreadfall Reach. -/
def SEA_157_R : CardDef := { expedition SEA_157_R_meta with status := .full }
/-- Expedition to Horizon's Mantle. -/
def SEA_158_R : CardDef := { expedition SEA_158_R_meta with status := .full }

/-- Thiev'n Varmints allows its attacker to take one counter from Treasure Island. -/
def SEA_172_R : CardDef := { WTR.draftCard SEA_172_R_meta [
  .triggered .onAttack false none none { body := .prim (.treasureIsland (.takeOne false)) } ]
  with status := .full }

/-- Chart a Course chooses its attack by turn ordinal and can add a gold counter. -/
def chartACourse (base : CardDef) (ordinal : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.attackOrdinal ordinal) (.addPower (.const 3)) .thisTurn,
    .prim (.treasureIsland (.addGold true)) ] })

/-- Chart a Course, red. -/
def SEA_173_R : CardDef := { chartACourse SEA_173_R_meta 1 with status := .full }
/-- Chart a Course, yellow. -/
def SEA_174_Y : CardDef := { chartACourse SEA_174_Y_meta 2 with status := .full }
/-- Chart a Course, blue. -/
def SEA_175_B : CardDef := { chartACourse SEA_175_B_meta 3 with status := .full }

/-- Tricorn of Saltwater Death can discard a Watery Grave card to draw when it defends. -/
def AGB_004 : CardDef :=
  let watery : CardFilter := { keywords := [.wateryGrave] }
  let draw := Effect.prim (.draw .controller (.const 1))
  { WTR.draftCard AGB_004_meta [.triggered .onDefend false none none {
      body := .ifThen (.zoneCountGe .controller .hand watery 1)
        (.may (.discardChosen .controller watery watery draw .nop) .nop) .nop }]
    with status := .full }

/-- Tit for Tat taps one hero and untaps a different hero. -/
def SEA_211_B : CardDef := { WTR.draftCard SEA_211_B_meta [] (some {
  targets := [{ kind := .livingCard, filter := { types := [.hero] } },
    { kind := .livingCard, filter := { types := [.hero] }, distinctFromEarlier := true }]
  body := .seqL [.prim (.tapCards (.selected (.slot 0) true)),
    .prim (.tapCards (.selected (.slot 1) false))] }) with status := .full }

/-- Prepare the next Pirate ally attack to take one card and reward the successful loot. -/
def pirateAllyLoot (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [] (some {
    body := .grant (.nextAttack { supertypes := [.class_ .pirate], subtypes := [.ally] })
      (.grantTrigger .onHitHero none reward) .thisTurn })

/-- Loot the Arsenal makes Gold only when the chosen arsenal card is destroyed. -/
def AGB_027_B : CardDef :=
  { pirateAllyLoot AGB_027_B_meta (.prim (.destroyOneArsenal .defendingHero none (some DYN.DYN_243.id)))
    with status := .full }

/-- Loot the Hold makes Gold only when the hit hero discards a card. -/
def AGB_028_B : CardDef :=
  let gold := Effect.prim (.createToken .controller DYN.DYN_243.id 1)
  { pirateAllyLoot AGB_028_B_meta (.discardChosen .defendingHero .any .any gold .nop)
    with status := .full }

/-- Surface Shaking stores Seismic Surges and then cycles a hand subset up to their live count. -/
def SEA_251_B : CardDef :=
  let surge : CardFilter := { types := [.token], nameIn := ["Seismic Surge"] }
  { WTR.draftCard SEA_251_B_meta [
    .triggered .onEnterArena false none none {
      body := .prim (.createToken .controller WTR.WTR_075.id 3) },
    .triggered .onStartOfActionPhase false none none {
      body := .seqL [
        .prim (.destroy .self_), .prim (.cycleHandOnDeckBottom 0 (liveMaximum := some (.controlledPermanentCountPlus surge 0))) ] } ]
    with status := .full }

/-- Deny Redemption's attack pierces prevention, and discarding it forbids all life gain. -/
def SEA_254_R : CardDef :=
  { WTR.draftCard SEA_254_R_meta [
    .triggered .onAttackHero false none (some (.compareLifeToDefendingHero .lt)) {
      body := .prim (.dealDamage .arcane .defendingHero (.const 1) false) },
    .discardFromHand { body := .prim (.lifeGainEffect .prohibitThisTurn) } ]
    with status := .full }

/-- Clap ‘Em in Irons binds one Pirate as the item enters, even if it was already tapped. -/
def SEA_209_B : CardDef :=
  { WTR.draftCard SEA_209_B_meta [
    .triggered .onEnterArena false none none {
      targets := [{ kind := .livingCard, filter := { supertypes := [.class_ .pirate] } }]
      body := .seqL [
        .prim (.tapCards (.selected (.slot 0) true)),
        .grant (.obj (.slot 0)) .cantUntap .whileSourceInArena ] },
    .triggered .onStartOfTurn false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Escalate Bloodshed watches draws and phase boundaries of all heroes. -/
def SEA_253_R : CardDef :=
  { WTR.draftCard SEA_253_R_meta [
    .triggered .onAnyHeroDrawDuringActionPhase false none none {
      body := .prim (.loseLife (.ownerOfSlot 0) (.const 1)) },
    .triggered .onEachActionPhase false none none {
      body := .prim (.draw (.ownerOfSlot 0) (.const 1)) },
    .triggered .onEachEndPhase false none none {
      body := .ifThen .anyWeaponAttackedThisTurn .nop (.prim (.destroy .self_)) } ]
    with status := .full }

/-- Riddle with Regret records the number of Auras at the end-phase boundary. -/
def SEA_256_R : CardDef :=
  { WTR.draftCard SEA_256_R_meta [
    .triggered .onEachEndPhase false none none {
      body := .prim (.lifeLossEffect (.forPhasePermanentCount { subtypes := [.aura] } 3)) } ]
    with status := .full }

/-- Herald of Sekem declares its damage target before offering one yellow card from hand. -/
def SEA_260_R : CardDef :=
  { WTR.draftCard SEA_260_R_meta [
    .triggered .onAttack false none none {
      targets := [{ kind := .livingCard, resolveUntargetedEffects := true }]
      body := .prim (.putHandCardIntoSoul true
        { arcaneDamage := some (.inl (.slot 0), 2) } { color := some .yellow }) } ]
    with status := .full }

/-- Each Jack optionally banishes Nimblism to strengthen its own attack and grant Go Again. -/
def jackPirate (base : CardDef) (filter : CardFilter) (untapFirst : Bool) : CardDef :=
  let reward := Effect.seqL [
    .grant .self_ (.addPower (.const 1)) .thisChainLink,
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink ]
  WTR.draftCard base [
    .triggered .onAttack false none none {
      body := .banishChosen .controller .graveyard true .any reward .nop { nameIn := ["Nimblism"] } },
    .triggered .onHitHero false none none {
      body := .prim (.permanentControl (.stealUntilActionPhaseEnd .defendingHero filter untapFirst)) } ]

/-- Jack Be Nimble takes an opposing Item until the action phase ends. -/
def SEA_201_R : CardDef :=
  { jackPirate SEA_201_R_meta { subtypes := [.item] } false with status := .full }

/-- Jack Be Quick untaps and takes an opposing Ally until the action phase ends. -/
def SEA_202_R : CardDef :=
  { jackPirate SEA_202_R_meta { subtypes := [.ally] } true with status := .full }

/-- Preach Modesty limits creation by hero abilities while its controller spends its balance counter. -/
def SEA_252_R : CardDef :=
  let balance := CounterKind.named "balance"
  let destroy := Effect.prim (.destroy .self_)
  let spend := Effect.prim (.removeCounter .self_ balance (.const 1))
  let card := WTR.draftCard SEA_252_R_meta [
    .triggered .onStartOfActionPhase false none none {
      body := .ifThen (.sourceCounterLt balance 1) destroy (.chooseOneL [spend, destroy]) },
    .static_ none .self_ .forbidHeroCreation ]
  { card with front := { card.front with entryCounters := [(balance, 1)] }, status := .full }

/-- Anka can attack or force a discard the next time an opposing hero draws this action phase. -/
def SEA_262_Y : CardDef :=
  let watery : CardFilter := { keywords := [.wateryGrave] }
  { WTR.draftCard SEA_262_Y_meta [
    pirateAttack 1,
    .activated .instant false {} [{ cost := .tapSource }, { cost := .discardChoice watery 1 }]
      none false { body := .prim (.heroGroup .discardOnNextOpposingDraw) } ]
    with status := .full }

/-- Not So Fast makes the next opening of an opposing Gold token draw one card for its caster. -/
def SEA_149_Y : CardDef := { WTR.draftCard SEA_149_Y_meta [] (some {
  body := .grant (.player .controller) .replaceNextOpposingGoldDraw .thisTurn }) with status := .full }

/-- Burn Bare can burn a living target or be discarded to destroy an attacking Phantasm card. -/
def SEA_255 : CardDef := { WTR.draftCard SEA_255_meta [
  .discardFromHand {
    targets := [{ kind := .attackTargetingYou, filter := { keywords := [.phantasm] } }]
    body := .prim (.destroy (.slot 0)) } ] (some {
  targets := [{ kind := .livingCard }]
  body := .prim (.dealDamageToLiving .arcane (.slot 0) (.const 6)) }) with status := .full }

/-- Polly returns to its owner untethered and tapped after paying its own banishment. -/
def SEA_003 : CardDef := { WTR.draftCard SEA_003_meta [
  .activated .action false { actionPoints := 1 } [{ cost := .tapSource }, { cost := .banishSelf }]
    none false { body := .prim (.banishedCardEffect (.returnTappedWithCounter .steam)) } ] with status := .full }

/-- Sticky Fingers leaves its perch to attack and steals an opposing hero’s Gold before damage. -/
def SEA_124 : CardDef := { WTR.draftCard SEA_124_meta [
  pirateAttack 0,
  .static_ none .self_ .unequipOnAttack,
  .triggered .onAttackHero false none none {
    body := .prim (.permanentControl (.stealGold .defendingHero)) } ] with status := .full }

/-- Sealace Sarong turns a blue Arrow face up and grants that card Go Again this turn. -/
def SEA_095 : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow], color := some .blue }
  { WTR.draftCard SEA_095_meta [
    .activated .instant false {}
      [{ cost := .tapSource }, { cost := .turnMatchingArsenalFaceUp arrow }]
      none false { body := .prim (.arsenalEffect .paidFaceUpGoAgain) } ] with status := .full }

/-- Graven Justaucorpse converts the chosen discard's pitch into resources. -/
def AGB_005 : CardDef :=
  let pitch : VarId := ⟨0⟩
  { WTR.draftCard AGB_005_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .discardChosen .controller .any .any (.prim (.gainResource .controller (.varVal pitch))) .nop
        (bindPitch := some pitch) } ] with status := .full }

/-- Breakwater Undertow grants a Pirate ally attack Go Again and destroys its ally at chain close. -/
def AGB_007 : CardDef :=
  let targets := [{ kind := .attackOnChainOrQueue, filter := {
    subtypes := [.ally], supertypes := [.class_ .pirate] } }]
  { WTR.draftCard AGB_007_meta [
    .activated .attackReaction false {} [{ cost := .destroySelf }] none false {
      targets
      body := .seqL [
        .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink,
        .destroyAttackSourceOnCombatClose (.slot 0)] } ] with status := .full }

/-- Supported High Seas and Armory Deck behavior overrides. -/
def overrides : List CardDef := [AGB_005, AGB_007, SEA_264_Y, SEA_098_R, SEA_003, SEA_095, SEA_124, SEA_255, SEA_149_Y, SEA_201_R, SEA_202_R, SEA_252_R, SEA_262_Y, SEA_209_B, SEA_253_R, SEA_256_R, SEA_260_R, SEA_251_B, SEA_254_R, AGB_027_B, AGB_028_B, SEA_211_B,
  AGB_004,
  SEA_247, SEA_144_B, SEA_151_Y, SEA_155_R, SEA_156_R, SEA_157_R, SEA_158_R,
  SEA_172_R, SEA_173_R, SEA_174_Y, SEA_175_B,
  SEA_011_R, SEA_014_B, SEA_048_B, SEA_099_R, SEA_261_B,
  SEA_043, SEA_044, SEA_045,
  SEA_001, SEA_002, SEA_082, SEA_083, SEA_123,
  SEA_061_Y, SEA_093, SEA_148_B, SEA_188_Y,
  SEA_125, SEA_131_Y, SEA_184,
  SEA_050_Y, SEA_051_Y, SEA_087_Y, SEA_194_B, SEA_250_Y,
  SEA_132_B, SEA_176_B, SEA_177_B, SEA_178_B, SEA_203_R, SEA_204_Y, SEA_205_B,
  SEA_085_R, SEA_086_R, SEA_089_B, SEA_090_B, SEA_091_B,
  SEA_059_Y, SEA_100_R, SEA_107_R, SEA_108_R, SEA_191_B, SEA_193_B,
  SEA_103_B, SEA_104_B, SEA_105_B, SEA_109_R,
  SEA_080,
  SEA_005_Y, SEA_006, SEA_007, SEA_012_R, SEA_013_R, SEA_136_Y, SEA_145_B, SEA_150_B, SEA_216_R,
  SEA_015_R, SEA_016_Y, SEA_017_B, SEA_018_R, SEA_019_Y, SEA_020_B, SEA_023_B,
  SEA_053_R, SEA_054_R, SEA_055_R,
  SEA_009, SEA_024_R, SEA_025_Y, SEA_026_B, SEA_027_R, SEA_028_Y, SEA_029_B,
  SEA_223_R, SEA_224_Y, SEA_225_B,
  SEA_179,
  SEA_133_B, SEA_146_B, SEA_147_B,
  SEA_088_Y,
  SEA_021_B,
  SEA_084, SEA_206_R, SEA_207_Y, SEA_208_B,
  SEA_130_R, SEA_138_R, SEA_139_Y, SEA_140_B, SEA_141_R, SEA_142_Y, SEA_143_B,
  SEA_198_R, SEA_199_Y, SEA_200_B, SEA_235_R, SEA_236_Y, SEA_237_B,
  SEA_245, SEA_187_Y,
  SEA_052_Y, SEA_060_Y, SEA_074_Y, SEA_075_Y, SEA_076_Y, SEA_077_Y, SEA_078_Y, SEA_079_Y, SEA_263_Y,
  SEA_189_B, SEA_190_B, SEA_192_B, SEA_195_B, SEA_196_B, SEA_197_B,
  SEA_046, SEA_047_R, SEA_081,
  SEA_062_R, SEA_063_Y, SEA_064_B, SEA_065_R, SEA_066_Y, SEA_067_B,
  SEA_068_R, SEA_069_Y, SEA_070_B, SEA_071_R, SEA_072_Y, SEA_073_B,
  SEA_249_R,
  SEA_056_B, SEA_057_B, SEA_058_B, SEA_183, SEA_186,
  SEA_180, SEA_241_R, SEA_242_Y, SEA_243_B,
  SEA_049_B,
  SEA_134_Y, SEA_135_Y,
  SEA_000_Y, SEA_215_Y,
  SEA_137_B,
  SEA_181,
  SEA_212_R, SEA_213_Y, SEA_214_B, SEA_226_R, SEA_227_Y, SEA_228_B,
  SEA_010, SEA_022_B, SEA_039_R, SEA_040_R, SEA_041_R, SEA_101_R, SEA_210_B,
    SEA_120_R, SEA_121_Y, SEA_122_B,
  SEA_220_R, SEA_221_Y, SEA_222_B,
  SEA_159_R, SEA_160_Y, SEA_161_B, SEA_162_Y, SEA_163_Y, SEA_164_Y, SEA_165_Y,
  SEA_169_R, SEA_170_Y, SEA_171_B,
  SEA_004_Y, SEA_008, SEA_042, SEA_096,
  SEA_030_R, SEA_031_Y, SEA_032_B, SEA_033_R, SEA_034_Y, SEA_035_B, SEA_036_R, SEA_037_Y, SEA_038_B,
  SEA_185, SEA_094, SEA_097, SEA_182,
  SEA_092_B, SEA_102_R, SEA_106_R, SEA_110_R, SEA_126, SEA_127, SEA_128, SEA_129,
  SEA_152_R, SEA_153_Y, SEA_154_B, SEA_166_R, SEA_167_Y, SEA_168_B,
  SEA_229_R, SEA_230_Y, SEA_231_B, SEA_257, SEA_258_B, SEA_259_Y]

/-- Logical cards first printed in High Seas or its launch Armory deck. -/
def seaCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.SEA

end
