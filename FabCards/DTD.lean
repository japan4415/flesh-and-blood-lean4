module

public import FabCards.DTD.Meta
public import FabCards.WTR
public import FabCards.ARC
public import FabCards.MON
public import FabCards.DYN

@[expose] public section

namespace FabCards.DTD

open Fab FabCards.DTD.Meta

/-- A yellow card in the controller's pitch zone enables the printed attack modifier. -/
def yellowPitch (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  let condition := Condition.zoneCountGe .controller .pitch { color := some .yellow } 1
  WTR.draftCard base [.static_ (some condition) .self_ modifier]

/-- Blistering Assault, red. -/
def DTD_091_R : CardDef := { yellowPitch DTD_091_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Blistering Assault, yellow. -/
def DTD_092_Y : CardDef := { yellowPitch DTD_092_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Blistering Assault, blue. -/
def DTD_093_B : CardDef := { yellowPitch DTD_093_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Searing Ray, red. -/
def DTD_097_R : CardDef := { yellowPitch DTD_097_R_meta (.addPower (.const 2)) with status := .full }

/-- Searing Ray, yellow. -/
def DTD_098_Y : CardDef := { yellowPitch DTD_098_Y_meta (.addPower (.const 2)) with status := .full }

/-- Searing Ray, blue. -/
def DTD_099_B : CardDef := { yellowPitch DTD_099_B_meta (.addPower (.const 2)) with status := .full }

/-- While this attack is active, reward the banishment of a card with at least six power this turn. -/
def shadowThreshold (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ (some .banishedSixPowerThisTurn) .self_ modifier]

/-- Wall Breaker, red. -/
def DTD_115_R : CardDef := { shadowThreshold DTD_115_R_meta (.grantKeyword .overpower) with status := .full }

/-- Wall Breaker, yellow. -/
def DTD_116_Y : CardDef := { shadowThreshold DTD_116_Y_meta (.grantKeyword .overpower) with status := .full }

/-- Wall Breaker, blue. -/
def DTD_117_B : CardDef := { shadowThreshold DTD_117_B_meta (.grantKeyword .overpower) with status := .full }

/-- Battlefield Breaker, red. -/
def DTD_121_R : CardDef := { shadowThreshold DTD_121_R_meta (.addPower (.const 1)) with status := .full }

/-- Battlefield Breaker, yellow. -/
def DTD_122_Y : CardDef := { shadowThreshold DTD_122_Y_meta (.addPower (.const 1)) with status := .full }

/-- Battlefield Breaker, blue. -/
def DTD_123_B : CardDef := { shadowThreshold DTD_123_B_meta (.addPower (.const 1)) with status := .full }

/-- Courage is consumed by the next attack action played or weapon attack activated. -/
def DTD_232 : CardDef := { WTR.draftCard DTD_232_meta [
    .triggered .onPlayAttackOrWeapon false none none { body := .seqL [
      .prim (.destroy .self_),
      .grant (.obj .currentAttack) (.addPower (.const 1)) .thisChainLink ] }] with status := .full }

/-- Ironsong Versus arms the next sword attack with a reward for hitting a hero. -/
def DTD_207 : CardDef :=
  let sword := { CardFilter.weaponAttack with subtypes := [.sword] }
  let reward := Effect.prim (.createToken .controller DTD_232.id 1)
  { WTR.draftCard DTD_207_meta [.activated .action true { actionPoints := 1, resources := 1 }
      [] none true {
        body := .grant (.nextAttack sword) (.grantTrigger .onHitHero none reward) .thisTurn }]
    with status := .full }

/-- Dyadic Carapace uses the standard Arcane Barrier and Temper rules. -/
def DTD_211 : CardDef := { DTD_211_meta with status := .full }

/-- Runic Reckoning reduces its own resource cost and strengthens one future Runeblade attack action. -/
def DTD_213_R : CardDef :=
  let runeblade := { CardFilter.attackAction with supertypes := [.class_ .runeblade] }
  { WTR.draftCard DTD_213_R_meta [ARC.runechantPlayDiscount] (some {
      body := .grant (.nextCardPlayed runeblade) (.addPower (.const 3)) .thisTurn })
    with status := .full }

/-- Frontline armor gets a defense counter at the start of its controller's end phase. -/
def frontline (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfEndPhase false none none {
    body := .prim (.addCounter .self_ .minusOneDefense (.const 1)) }]

/-- Frontline Helm. -/
def DTD_222 : CardDef := { frontline DTD_222_meta with status := .full }

/-- Frontline Plating. -/
def DTD_223 : CardDef := { frontline DTD_223_meta with status := .full }

/-- Frontline Gauntlets. -/
def DTD_224 : CardDef := { frontline DTD_224_meta with status := .full }

/-- Frontline Legs. -/
def DTD_225 : CardDef := { frontline DTD_225_meta with status := .full }

/-- Rift Skitter, red, using the native Rune Gate and Blood Debt rules. -/
def DTD_152_R : CardDef := { DTD_152_R_meta with status := .full }

/-- Rift Skitter, yellow, using the native Rune Gate and Blood Debt rules. -/
def DTD_153_Y : CardDef := { DTD_153_Y_meta with status := .full }

/-- Rift Skitter, blue, using the native Rune Gate and Blood Debt rules. -/
def DTD_154_B : CardDef := { DTD_154_B_meta with status := .full }

/-- Vantom Banshee, red, using the native Rune Gate and Blood Debt rules. -/
def DTD_155_R : CardDef := { DTD_155_R_meta with status := .full }

/-- Vantom Banshee, yellow, using the native Rune Gate and Blood Debt rules. -/
def DTD_156_Y : CardDef := { DTD_156_Y_meta with status := .full }

/-- Vantom Banshee, blue, using the native Rune Gate and Blood Debt rules. -/
def DTD_157_B : CardDef := { DTD_157_B_meta with status := .full }

/-- Vantom Wraith, red, using the native Rune Gate and Blood Debt rules. -/
def DTD_158_R : CardDef := { DTD_158_R_meta with status := .full }

/-- Vantom Wraith, yellow, using the native Rune Gate and Blood Debt rules. -/
def DTD_159_Y : CardDef := { DTD_159_Y_meta with status := .full }

/-- Vantom Wraith, blue, using the native Rune Gate and Blood Debt rules. -/
def DTD_160_B : CardDef := { DTD_160_B_meta with status := .full }

/-- Apply the Banneret's Solflare effect when it is charged to soul. -/
def solflare (base : CardDef) (body : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onChargedToSoul false none none { body }]

/-- Banneret of Courage creates a Courage token. -/
def DTD_048_Y : CardDef :=
  { solflare DTD_048_Y_meta (.prim (.createToken .controller DTD_232.id 1)) with status := .full }

/-- Banneret of Gallantry creates a Quicken token. -/
def DTD_049_Y : CardDef :=
  { solflare DTD_049_Y_meta (.prim (.createToken .controller WTR.WTR_225.id 1)) with status := .full }

/-- Banneret of Protection creates a Spellbane Aegis token. -/
def DTD_050_Y : CardDef :=
  { solflare DTD_050_Y_meta (.prim (.createToken .controller DYN.DYN_246.id 1)) with status := .full }

/-- Banneret of Resilience adds one defense to the next action card its hero defends with. -/
def DTD_054_Y : CardDef :=
  { solflare DTD_054_Y_meta
      (.grant (.nextDefend { types := [.action] }) (.addDefense (.const 1)) .thisTurn)
    with status := .full }

/-- Banneret of Salvation gains one life the next time its hero hits this turn. -/
def DTD_055_Y : CardDef :=
  { solflare DTD_055_Y_meta
      (.onAttackHitThisTurn {} (.prim (.gainLife .controller (.const 1))))
    with status := .full }

/-- Banneret of Vigor gains one resource the next time its hero hits this turn. -/
def DTD_056_Y : CardDef :=
  { solflare DTD_056_Y_meta
      (.onAttackHitThisTurn {} (.prim (.gainResource .controller (.const 1))))
    with status := .full }

/-- Light of Sol reveals the top card on pitch and may move a yellow card into soul. -/
def DTD_000_Y : CardDef :=
  { WTR.draftCard DTD_000_Y_meta [.triggered .onPitch false none none {
      body := .prim (.revealDeckTop (.putMatchInSoul { color := some .yellow } true)) }]
    with status := .full }

/-- Beaming Bravado, red. -/
def DTD_057_R : CardDef :=
  { MON.optionalCharge DTD_057_R_meta [.static_ (some (.chargedColorForPlay .yellow)) .self_ (.addPower (.const 1))] with status := .full }

/-- Beaming Bravado, yellow. -/
def DTD_058_Y : CardDef :=
  { MON.optionalCharge DTD_058_Y_meta [.static_ (some (.chargedColorForPlay .yellow)) .self_ (.addPower (.const 1))] with status := .full }

/-- Beaming Bravado, blue. -/
def DTD_059_B : CardDef :=
  { MON.optionalCharge DTD_059_B_meta [.static_ (some (.chargedColorForPlay .yellow)) .self_ (.addPower (.const 1))] with status := .full }

/-- V for Valor pays a resource, destroys itself, and charges to strengthen the targeted attack. -/
def vForValor (base : CardDef) (bonus : Int) : CardDef :=
  WTR.draftCard base [.activated .attackReaction false { resources := 1 }
    [{ cost := .destroySelf }, { cost := .chargeHandCard }] none false {
      targets := [{ kind := .anyAttack }]
      body := .grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink }]

/-- V for Valor, red. -/
def DTD_060_R : CardDef := { vForValor DTD_060_R_meta 3 with status := .full }

/-- V for Valor, yellow. -/
def DTD_061_Y : CardDef := { vForValor DTD_061_Y_meta 2 with status := .full }

/-- V for Valor, blue. -/
def DTD_062_B : CardDef := { vForValor DTD_062_B_meta 1 with status := .full }

/-- Glaring Impact, red. -/
def DTD_063_R : CardDef :=
  { MON.optionalCharge DTD_063_R_meta [.static_ (some (.chargedColorForPlay .yellow)) .self_ (.grantKeyword .overpower)] with status := .full }

/-- Glaring Impact, yellow. -/
def DTD_064_Y : CardDef :=
  { MON.optionalCharge DTD_064_Y_meta [.static_ (some (.chargedColorForPlay .yellow)) .self_ (.grantKeyword .overpower)] with status := .full }

/-- Glaring Impact, blue. -/
def DTD_065_B : CardDef :=
  { MON.optionalCharge DTD_065_B_meta [.static_ (some (.chargedColorForPlay .yellow)) .self_ (.grantKeyword .overpower)] with status := .full }

/-- Light the Way, red. -/
def DTD_066_R : CardDef :=
  { MON.optionalCharge DTD_066_R_meta [.triggered .onHit false none (some (.chargedColorForPlay .yellow)) { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }] with status := .full }

/-- Light the Way, yellow. -/
def DTD_067_Y : CardDef :=
  { MON.optionalCharge DTD_067_Y_meta [.triggered .onHit false none (some (.chargedColorForPlay .yellow)) { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }] with status := .full }

/-- Light the Way, blue. -/
def DTD_068_B : CardDef :=
  { MON.optionalCharge DTD_068_B_meta [.triggered .onHit false none (some (.chargedColorForPlay .yellow)) { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink }] with status := .full }

/-- Strengthen the next attack that actually pays a Charge cost. -/
def chargeOfLightBrigade (base : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard base [] (some {
    body := .grant (.nextAttackWithCost .charge) (.addPower (.const amount)) .thisTurn })


/-- Charge of the Light Brigade, red. -/
def DTD_072_R : CardDef :=
  { chargeOfLightBrigade DTD_072_R_meta 3 with status := .full }

/-- Charge of the Light Brigade, yellow. -/
def DTD_073_Y : CardDef :=
  { chargeOfLightBrigade DTD_073_Y_meta 2 with status := .full }

/-- Charge of the Light Brigade, blue. -/
def DTD_074_B : CardDef :=
  { chargeOfLightBrigade DTD_074_B_meta 1 with status := .full }

/-- Resolve the printed reward from the life-loss history when the combat chain closes. -/
def lifeLossOnClose (base : CardDef) (body : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onChainClose false none none { body }]

/-- Widespread Annihilation. -/
def DTD_137_B : CardDef :=
  { lifeLossOnClose DTD_137_B_meta (.prim (.banishFromHeroesWithLifeLoss .hand)) with status := .full }

/-- Widespread Destruction. -/
def DTD_138_Y : CardDef :=
  { lifeLossOnClose DTD_138_Y_meta (.prim (.banishFromHeroesWithLifeLoss .arsenal)) with status := .full }

/-- Widespread Ruin. -/
def DTD_139_R : CardDef :=
  { lifeLossOnClose DTD_139_R_meta (.prim (.banishFromHeroesWithLifeLoss .deck)) with status := .full }

/-- Deathly Delight, red. -/
def DTD_143_R : CardDef :=
  { lifeLossOnClose DTD_143_R_meta (.prim (.gainLife .controller .heroesWithLifeLossThisTurn)) with status := .full }

/-- Deathly Delight, yellow. -/
def DTD_144_Y : CardDef :=
  { lifeLossOnClose DTD_144_Y_meta (.prim (.gainLife .controller .heroesWithLifeLossThisTurn)) with status := .full }

/-- Deathly Delight, blue. -/
def DTD_145_B : CardDef :=
  { lifeLossOnClose DTD_145_B_meta (.prim (.gainLife .controller .heroesWithLifeLossThisTurn)) with status := .full }

/-- Deathly Wail, red. -/
def DTD_146_R : CardDef :=
  { lifeLossOnClose DTD_146_R_meta (.prim (.createTokenAmount .controller ARC.ARC_112.id .heroesWithLifeLossThisTurn)) with status := .full }

/-- Deathly Wail, yellow. -/
def DTD_147_Y : CardDef :=
  { lifeLossOnClose DTD_147_Y_meta (.prim (.createTokenAmount .controller ARC.ARC_112.id .heroesWithLifeLossThisTurn)) with status := .full }

/-- Deathly Wail, blue. -/
def DTD_148_B : CardDef :=
  { lifeLossOnClose DTD_148_B_meta (.prim (.createTokenAmount .controller ARC.ARC_112.id .heroesWithLifeLossThisTurn)) with status := .full }

/-- Flicker Trick defends with Mirage. -/
def DTD_218_R : CardDef := { DTD_218_R_meta with status := .full }

/-- Bastion of Unity. -/
def DTD_206 : CardDef :=
  { WTR.unityArmor DTD_206_meta with status := .full }

/-- Dusk till Dawn Shadow Brute cards that banish one random hand card after pitching. -/
def handBanishPlay (base : CardDef) (abilities : List Ability := [])
    (body : Effect := .nop) : CardDef :=
  WTR.draftCard base abilities (some { extraCosts := [{ cost := .banishRandom 1 true }], body })

/-- An attack whose power or keyword depends on its exact random hand payment. -/
def sixPowerHandBanishAttack (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  handBanishPlay base [.static_ (some MON.sixPowerForBanishCost) .self_ modifier]

/-- Give the next Brute or Shadow attack, including a qualifying weapon, extra power. -/
def shadenScream (base : CardDef) (power : Int) : CardDef :=
  let eligible : CardFilter := { anySupertypes := [.class_ .brute, .talent .shadow] }
  handBanishPlay base [] (.grant (.nextAttack eligible) (.addPower (.const power)) .thisTurn)

/-- Ram Raider, red. -/
def DTD_112_R : CardDef :=
  { sixPowerHandBanishAttack DTD_112_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Ram Raider, yellow. -/
def DTD_113_Y : CardDef :=
  { sixPowerHandBanishAttack DTD_113_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Ram Raider, blue. -/
def DTD_114_B : CardDef :=
  { sixPowerHandBanishAttack DTD_114_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Shaden Scream, red. -/
def DTD_118_R : CardDef :=
  { shadenScream DTD_118_R_meta 5 with status := .full }

/-- Shaden Scream, yellow. -/
def DTD_119_Y : CardDef :=
  { shadenScream DTD_119_Y_meta 4 with status := .full }

/-- Shaden Scream, blue. -/
def DTD_120_B : CardDef :=
  { shadenScream DTD_120_B_meta 3 with status := .full }

/-- Shaden Swing, red. -/
def DTD_124_R : CardDef :=
  { handBanishPlay DTD_124_R_meta with status := .full }

/-- Shaden Swing, yellow. -/
def DTD_125_Y : CardDef :=
  { handBanishPlay DTD_125_Y_meta with status := .full }

/-- Shaden Swing, blue. -/
def DTD_126_B : CardDef :=
  { handBanishPlay DTD_126_B_meta with status := .full }

/-- Tribute to Demolition, red. -/
def DTD_127_R : CardDef :=
  { sixPowerHandBanishAttack DTD_127_R_meta (.addPower (.const 2)) with status := .full }

/-- Tribute to Demolition, yellow. -/
def DTD_128_Y : CardDef :=
  { sixPowerHandBanishAttack DTD_128_Y_meta (.addPower (.const 2)) with status := .full }

/-- Tribute to Demolition, blue. -/
def DTD_129_B : CardDef :=
  { sixPowerHandBanishAttack DTD_129_B_meta (.addPower (.const 2)) with status := .full }

/-- Tribute to the Legions of Doom, red. -/
def DTD_130_R : CardDef :=
  { sixPowerHandBanishAttack DTD_130_R_meta (.addPower (.const 2)) with status := .full }

/-- Tribute to the Legions of Doom, yellow. -/
def DTD_131_Y : CardDef :=
  { sixPowerHandBanishAttack DTD_131_Y_meta (.addPower (.const 2)) with status := .full }

/-- Tribute to the Legions of Doom, blue. -/
def DTD_132_B : CardDef :=
  { sixPowerHandBanishAttack DTD_132_B_meta (.addPower (.const 2)) with status := .full }

/-- Permit the card to be played from banishment, where its cost is reduced by two. -/
def inexpensiveFromBanishment (base : CardDef) (play : EffectDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ .playableFromBanished,
    .static_ (some .playedFromBanished) .self_ (.modifyCost (-2)) ] (some play)

/-- Grim Feast restores life in either permitted play zone. -/
def grimFeast (base : CardDef) (amount : Nat) : CardDef :=
  inexpensiveFromBanishment base { body := .prim (.gainLife .controller (.const amount)) }

/-- A targeted hero banishes their own top card and loses one life if its color matches. -/
def vileInquisition (base : CardDef) (color : ColorStrip) : CardDef :=
  let target : PlayerRef := .ownerOfSlot 0
  inexpensiveFromBanishment base {
    targets := [{ kind := .hero }]
    body := .bindBanishTopCount target 1 { color := some color } ⟨0⟩
      (.prim (.loseLife target (.varVal ⟨0⟩))) }

/-- Grim Feast, red. -/
def DTD_175_R : CardDef := { grimFeast DTD_175_R_meta 3 with status := .full }

/-- Grim Feast, yellow. -/
def DTD_176_Y : CardDef := { grimFeast DTD_176_Y_meta 2 with status := .full }

/-- Grim Feast, blue. -/
def DTD_177_B : CardDef := { grimFeast DTD_177_B_meta 1 with status := .full }

/-- Vile Inquisition, red. -/
def DTD_178_R : CardDef := { vileInquisition DTD_178_R_meta .red with status := .full }

/-- Vile Inquisition, yellow. -/
def DTD_179_Y : CardDef := { vileInquisition DTD_179_Y_meta .yellow with status := .full }

/-- Vile Inquisition, blue. -/
def DTD_180_B : CardDef := { vileInquisition DTD_180_B_meta .blue with status := .full }

/-- Scowling Flesh Bag can intimidate a declared hero when it defends (CR 8.5.10b). -/
def DTD_200 : CardDef := { WTR.draftCard DTD_200_meta [
    .triggered .onDefend false none none {
      targets := [{ kind := .hero }], body := .prim (.intimidate (.ownerOfSlot 0)) } ]
  with status := .full }

/-- Bequest the Vast Beyond uses Runechants still controlled when the qualifying card is paid for. -/
def DTD_212_R : CardDef :=
  let filter : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .runeblade] }
  { WTR.draftCard DTD_212_R_meta [] (some {
      body := .grant (.nextCardPlayed filter) (.modifyPlayCostPerRunechant (-1)) .thisTurn })
    with status := .full }

/-- Mischievous Meeps gains control of a qualifying item, or draws if the gain fails. -/
def DTD_227_R : CardDef := { WTR.draftCard DTD_227_R_meta [
    .triggered .onHitHero false none none {
      body := .prim (.transferPermanent .defendingHero .controller { subtypes := [.item], maxCost := some 2 } true) } ]
  with status := .full }

/-- Require an attack action card with Herald in its name. -/
def heraldCardTarget : TargetSpec :=
  { kind := .combatCard, filter := { CardFilter.attackAction with nameContains := some "Herald" } }

/-- Strengthen the chosen Herald card. -/
def heraldCardModifier (card : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [heraldCardTarget]
    body := .grant (.obj (.slot 0)) modifier .thisTurn })

/-- Give the chosen Herald Go Again and strengthen the next Angel attack. -/
def angelicDescent (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [heraldCardTarget]
    body := .seqL [
      .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisTurn,
      .grant (.nextAttack { subtypes := [.angel] }) (.addPower (.const amount)) .thisTurn ] })

/-- Give the chosen Herald additional power. -/
def angelicWrath (card : CardDef) (amount : Int) : CardDef :=
  heraldCardModifier card (.addPower (.const amount))

/-- Weaken the card defending the selected Herald attack until the chain closes. -/
def celestialReprimand (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [{ kind := .cardDefendingAttack { nameContains := some "Herald" } }]
    body := .grant (.obj (.slot 0)) (.addPower (.const (-amount))) .thisCombatChain })

/-- Give the chosen Herald additional defense. -/
def celestialResolve (card : CardDef) (amount : Int) : CardDef :=
  heraldCardModifier card (.addDefense (.const amount))

/-- Angelic Descent, red. -/
def DTD_032_R : CardDef := { angelicDescent DTD_032_R_meta 3 with status := .full }

/-- Angelic Descent, yellow. -/
def DTD_033_Y : CardDef := { angelicDescent DTD_033_Y_meta 2 with status := .full }

/-- Angelic Descent, blue. -/
def DTD_034_B : CardDef := { angelicDescent DTD_034_B_meta 1 with status := .full }

/-- Angelic Wrath, red. -/
def DTD_035_R : CardDef := { angelicWrath DTD_035_R_meta 4 with status := .full }

/-- Angelic Wrath, yellow. -/
def DTD_036_Y : CardDef := { angelicWrath DTD_036_Y_meta 3 with status := .full }

/-- Angelic Wrath, blue. -/
def DTD_037_B : CardDef := { angelicWrath DTD_037_B_meta 2 with status := .full }

/-- Celestial Reprimand, red. -/
def DTD_038_R : CardDef := { celestialReprimand DTD_038_R_meta 3 with status := .full }

/-- Celestial Reprimand, yellow. -/
def DTD_039_Y : CardDef := { celestialReprimand DTD_039_Y_meta 2 with status := .full }

/-- Celestial Reprimand, blue. -/
def DTD_040_B : CardDef := { celestialReprimand DTD_040_B_meta 1 with status := .full }

/-- Celestial Resolve, red. -/
def DTD_041_R : CardDef := { celestialResolve DTD_041_R_meta 5 with status := .full }

/-- Celestial Resolve, yellow. -/
def DTD_042_Y : CardDef := { celestialResolve DTD_042_Y_meta 4 with status := .full }

/-- Celestial Resolve, blue. -/
def DTD_043_B : CardDef := { celestialResolve DTD_043_B_meta 3 with status := .full }

/-- Rugged Roller can be activated after a settled roll of six this turn. -/
def DTD_199 : CardDef :=
  { WTR.draftCard DTD_199_meta [
    .activated .action true { resources := 1, actionPoints := 1 } []
      (some (.rolledDieResult 6 6)) false { body := .prim .weaponAttack } ]
    with status := .full }

/-- Blessing of Salvation can use instant timing after the hero's soul receives a card. -/
def blessingOfSalvation (base : CardDef) (life : Nat) : CardDef :=
  WTR.draftCard { base with front := { base.front with instantTiming := some .afterCardEnteredSoul } } []
    (some { body := .prim (.gainLife .controller (.const life)) })

/-- Blessing of Salvation, red. -/
def DTD_085_R : CardDef := { blessingOfSalvation DTD_085_R_meta 3 with status := .full }

/-- Blessing of Salvation, yellow. -/
def DTD_086_Y : CardDef := { blessingOfSalvation DTD_086_Y_meta 2 with status := .full }

/-- Blessing of Salvation, blue. -/
def DTD_087_B : CardDef := { blessingOfSalvation DTD_087_B_meta 1 with status := .full }

/-- A Soul attack's bonus uses the current soul of the hero being attacked. -/
def soulAttack (base : CardDef) (bonus : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ (some .attackingHeroWithSoul) .self_ bonus]

/-- Soul Butcher gains two power while the attacked hero has a card in soul. -/
def soulButcher (base : CardDef) : CardDef := soulAttack base (.addPower (.const 2))

/-- Soul Butcher, red. -/
def DTD_181_R : CardDef := { soulButcher DTD_181_R_meta with status := .full }

/-- Soul Butcher, yellow. -/
def DTD_182_Y : CardDef := { soulButcher DTD_182_Y_meta with status := .full }

/-- Soul Butcher, blue. -/
def DTD_183_B : CardDef := { soulButcher DTD_183_B_meta with status := .full }

/-- Soul Cleaver gains Go Again while the attacked hero has a card in soul. -/
def soulCleaver (base : CardDef) : CardDef := soulAttack base (.grantKeyword .goAgain)

/-- Soul Cleaver, red. -/
def DTD_184_R : CardDef := { soulCleaver DTD_184_R_meta with status := .full }

/-- Soul Cleaver, yellow. -/
def DTD_185_Y : CardDef := { soulCleaver DTD_185_Y_meta with status := .full }

/-- Soul Cleaver, blue. -/
def DTD_186_B : CardDef := { soulCleaver DTD_186_B_meta with status := .full }

/-- Resounding Courage modifies a Light Warrior attack and rewards Charge independently. -/
def resoundingCourage (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .anyAttack, filter := { supertypes := [.class_ .warrior, .talent .light] } }]
    body := .seqL [
      .grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink,
      .ifThen .chargedThisTurn (.prim (.createToken .controller DTD_232.id 1)) .nop ] })

/-- Resounding Courage, red. -/
def DTD_069_R : CardDef := { resoundingCourage DTD_069_R_meta 3 with status := .full }

/-- Resounding Courage, yellow. -/
def DTD_070_Y : CardDef := { resoundingCourage DTD_070_Y_meta 2 with status := .full }

/-- Resounding Courage, blue. -/
def DTD_071_B : CardDef := { resoundingCourage DTD_071_B_meta 1 with status := .full }

/-- Eloquence gives the specific non-attack action that triggered it Go Again (CR 8.6.23). -/
def DTD_233 : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { WTR.draftCard DTD_233_meta [.triggered (.onPlayCard nonAttack) false none none {
    body := .seqL [
      .prim (.destroy .self_), .grant .playedCard (.grantKeyword .goAgain) .thisTurn ] }] with status := .full }

/-- These Shadow actions may be played from banishment and at instant timing after life loss. -/
def afterLifeLossAction (base : CardDef) (body : Effect) : CardDef :=
  let card := WTR.draftCard base [.static_ none .self_ .playableFromBanished] (some { body })
  { card with front := { card.front with instantTiming := some .afterHeroLifeLoss } }

/-- Funeral Moon creates a Runechant. -/
def DTD_140_R : CardDef :=
  { afterLifeLossAction DTD_140_R_meta (.prim (.createToken .controller ARC.runechantToken.id 1)) with
    status := .full }

/-- Requiem for the Damned creates Eloquence. -/
def DTD_141_R : CardDef :=
  { afterLifeLossAction DTD_141_R_meta (.prim (.createToken .controller DTD_233.id 1)) with
    status := .full }

/-- A power increase which is spent only on the next attack paid for with Rune Gate. -/
def nextRuneGatePower (power : Int) : Effect :=
  .grant (.nextAttackWithCost .runeGate) (.addPower (.const power)) .thisTurn

/-- Envelop in Darkness creates a Runechant before preparing a Rune Gate attack bonus. -/
def envelopInDarkness (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.createToken .controller ARC.runechantToken.id 1), nextRuneGatePower power ] })

/-- Envelop in Darkness, red. -/
def DTD_149_R : CardDef := { envelopInDarkness DTD_149_R_meta 3 with status := .full }

/-- Envelop in Darkness, yellow. -/
def DTD_150_Y : CardDef := { envelopInDarkness DTD_150_Y_meta 2 with status := .full }

/-- Envelop in Darkness, blue. -/
def DTD_151_B : CardDef := { envelopInDarkness DTD_151_B_meta 1 with status := .full }

/-- Putrid Stirrings prepares a Rune Gate attack bonus from either play origin. -/
def putridStirrings (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [.static_ none .self_ .playableFromBanished]
    (some { body := nextRuneGatePower power })

/-- Putrid Stirrings, red. -/
def DTD_161_R : CardDef := { putridStirrings DTD_161_R_meta 5 with status := .full }

/-- Putrid Stirrings, yellow. -/
def DTD_162_Y : CardDef := { putridStirrings DTD_162_Y_meta 4 with status := .full }

/-- Putrid Stirrings, blue. -/
def DTD_163_B : CardDef := { putridStirrings DTD_163_B_meta 3 with status := .full }

/-- Nasreth attacks once per turn and banishes one card from the hit hero's soul. -/
def DTD_193 : CardDef :=
  let light : CardFilter := { supertypes := [.talent .light] }
  { WTR.draftCard DTD_193_meta [
    .activated .action true { actionPoints := 1 } [] none false { body := .prim .allyAttack },
    .triggered .onHitHero false none none {
      body := .banishChosen .defendingHero .soul false light (.prim (.gainLife .controller (.const 1))) .nop }
    ] with status := .full }

/-- Oblivion creates Nasreth when its controller has exactly six Runechants. -/
def DTD_142_B : CardDef :=
  let card := WTR.draftCard DTD_142_B_meta []
    (some { body := .prim (.createToken .controller DTD_193.id 1) })
  { card with front := { card.front with playRequirement := some (.controlsExactlyRunechants 6) }
              status := .full }

/-- Dimenxxional Vortex discounts itself from banishment and each hero banishes from arsenal. -/
def DTD_171 : CardDef :=
  { WTR.draftCard DTD_171_meta [
    .static_ none .self_ .playableFromBanished,
    .static_ (some .playedFromBanished) .self_ (.modifyCost (-2))
    ] (some { body := .prim (.eachHeroBanishesCard true) }) with status := .full }

/-- Shadow equipment that can banish itself to prevent two damage from one event. -/
def darknessArmor (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.banishSelfToPreventDamage 2)]

/-- Both sides of Levia's demi-hero, starting in the inventory. -/
def DTD_164 : CardDef :=
  let raw := DTD_164_meta
  let front := { raw.front with
    abilities := [
      .activated .action false { actionPoints := 1 } [] none false {
        activationInventoryBanishmentCost := some 13
        body := .prim (.transform (.installInventoryDemiHero false)) },
      .static_ none .self_ .ownedCardsLoseBloodDebt ] }
  let back := raw.back.map fun face => { face with
    abilities := [
      .triggered (.onBloodDebtLifeThreshold 13) false none none {
        body := .may (.prim (.transform (.installInventoryDemiHero true))) .nop },
      .static_ none .self_ .playOneBloodDebtFromBanishment,
      .triggered .onCardInOwnBanishment false none none {},
      .static_ none .self_ .replaceBloodDebtLifeLoss ] }
  { raw with front, back, status := .partial }

/-- Shroud of Darkness. -/
def DTD_165 : CardDef := { darknessArmor DTD_165_meta with status := .full }

/-- Cloak of Darkness. -/
def DTD_166 : CardDef := { darknessArmor DTD_166_meta with status := .full }

/-- Grasp of Darkness. -/
def DTD_167 : CardDef := { darknessArmor DTD_167_meta with status := .full }

/-- Dance of Darkness. -/
def DTD_168 : CardDef := { darknessArmor DTD_168_meta with status := .full }

/-- Dabble in Darkness loses the pitch value of the card it banishes from deck top. -/
def DTD_169_R : CardDef :=
  { WTR.draftCard DTD_169_R_meta [.triggered .onAttack false none none {
    body := .prim (.banishTopForAttackPower (losePitch := true)) }] with status := .full }

/-- Censor prevents the hero it hit from playing the chosen name through their next turn. -/
def DTD_226_R : CardDef :=
  { WTR.draftCard DTD_226_R_meta [.triggered .onHitHero false none none {
      body := .prim (.restrictNamedCard none (.playerThroughNextTurn .defendingHero)) }]
    with status := .full }

/-- Lay to Rest strengthens the attack against a Shadow hero and may conceal one banished card on a hit. -/
def layToRest (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttackHero false none (some (.defendingHeroHasTalent .shadow)) {
      body := .grant .self_ (.addPower (.const 1)) .thisChainLink },
    .triggered .onHitHero false none none {
      body := .prim (.concealPublicCards (.choose { scope := .banished .defendingHero, optional := true })) } ]

/-- Lay to Rest, red. -/
def DTD_082_R : CardDef := { layToRest DTD_082_R_meta with status := .full }

/-- Lay to Rest, yellow. -/
def DTD_083_Y : CardDef := { layToRest DTD_083_Y_meta with status := .full }

/-- Lay to Rest, blue. -/
def DTD_084_B : CardDef := { layToRest DTD_084_B_meta with status := .full }

/-- Hungering Demigon can come from banishment while an opponent has a card in soul. -/
def hungeringDemigon (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ (some .opposingSoulNonempty) .self_ .playableFromBanished,
    .triggered .onHitHero false none none { body := .prim (.banishChosenSoulCard .defendingHero false) } ]

/-- Hungering Demigon, red. -/
def DTD_172_R : CardDef := { hungeringDemigon DTD_172_R_meta with status := .full }

/-- Hungering Demigon, yellow. -/
def DTD_173_Y : CardDef := { hungeringDemigon DTD_173_Y_meta with status := .full }

/-- Hungering Demigon, blue. -/
def DTD_174_B : CardDef := { hungeringDemigon DTD_174_B_meta with status := .full }

/-- Beseech the Demigon strengthens one banished attack action chosen as the card resolves. -/
def beseechTheDemigon (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.banishedCardEffect (.grant .attackAction (.power power))) })

/-- Beseech the Demigon, red. -/
def DTD_187_R : CardDef := { beseechTheDemigon DTD_187_R_meta 3 with status := .full }

/-- Beseech the Demigon, yellow. -/
def DTD_188_Y : CardDef := { beseechTheDemigon DTD_188_Y_meta 2 with status := .full }

/-- Beseech the Demigon, blue. -/
def DTD_189_B : CardDef := { beseechTheDemigon DTD_189_B_meta 1 with status := .full }

/-- Tear Through the Portal grants Go Again to an action of the corresponding color in banishment. -/
def tearThroughThePortal (base : CardDef) (color : ColorStrip) : CardDef :=
  WTR.draftCard base [] (some {
    body := .prim (.banishedCardEffect (.grant { types := [.action], color := some color } .goAgain)) })

/-- Tear Through the Portal, red. -/
def DTD_190_R : CardDef := { tearThroughThePortal DTD_190_R_meta .red with status := .full }

/-- Tear Through the Portal, yellow. -/
def DTD_191_Y : CardDef := { tearThroughThePortal DTD_191_Y_meta .yellow with status := .full }

/-- Tear Through the Portal, blue. -/
def DTD_192_B : CardDef := { tearThroughThePortal DTD_192_B_meta .blue with status := .full }

/-- Cleansing Light may use instant timing once a card has entered the controller's soul. -/
def cleansingLight (base : CardDef) (color : ColorStrip) : CardDef :=
  let timed := { base with front := { base.front with instantTiming := some .afterCardEnteredSoul } }
  WTR.draftCard timed [] (some {
    targets := [{ kind := .anyAura, filter := { color := some color } }]
    requiresValidObjectTarget := true
    body := .prim (.destroy (.slot 0)) })

/-- Cleansing Light, red. -/
def DTD_088_R : CardDef := { cleansingLight DTD_088_R_meta .red with status := .full }

/-- Cleansing Light, yellow. -/
def DTD_089_Y : CardDef := { cleansingLight DTD_089_Y_meta .yellow with status := .full }

/-- Cleansing Light, blue. -/
def DTD_090_B : CardDef := { cleansingLight DTD_090_B_meta .blue with status := .full }

/-- Break of Dawn prevents part of the next matching event from a Shadow source. -/
def breakOfDawn (base : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard base [] (some {
    body := .prim (.preventDamageOnce .controller (.const amount)
      (onlySource := some { supertypes := [.talent .shadow] })) })

/-- Break of Dawn, red. -/
def DTD_100_R : CardDef := { breakOfDawn DTD_100_R_meta 4 with status := .full }

/-- Break of Dawn, yellow. -/
def DTD_101_Y : CardDef := { breakOfDawn DTD_101_Y_meta 3 with status := .full }

/-- Break of Dawn, blue. -/
def DTD_102_B : CardDef := { breakOfDawn DTD_102_B_meta 2 with status := .full }

/-- A Light blessing rewards a card entering its player's soul and moves itself there next turn. -/
def soulEntryBlessing (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [
    .triggered .onCardEnteredSoul false none none { body := reward },
    .triggered .onStartOfTurn false none none { body := .prim (.moveCard .self_ .soul .top false) } ]

/-- Hell Hammer banishes itself after the combat chain on which it attacked closes. -/
def DTD_105 : CardDef :=
  { WTR.draftCard DTD_105_meta [
    .activated .action true { resources := 2, actionPoints := 1 } [] none false { body := .prim .weaponAttack },
    .triggered .onChainClose false none (some .sourceAttackedOnThisChain) { body := .prim (.banish .self_ false) } ]
    with status := .full }

/-- Slithering Shadowpede can be played from banishment on the turn it was banished from hand. -/
def DTD_109_R : CardDef :=
  { WTR.draftCard DTD_109_R_meta [
    .static_ (some .sourceBanishedFromHandThisTurn) .self_ .playableFromBanished ] with status := .full }

/-- Beaming Blade gains power once a yellow card has entered the controller's soul this turn. -/
def DTD_046 : CardDef :=
  { WTR.draftCard DTD_046_meta [WTR.weaponAttackAbility 2,
    .static_ (some (.colorEnteredSoulThisTurn .yellow)) .self_ (.addPower (.const 5)) ]
    with status := .full }

/-- Defending a Shadow attack strengthens all Light cards except Equipment until the chain closes. -/
def defenderOfDaybreak (card : CardDef) : CardDef :=
  let lightCards : CardFilter := { supertypes := [.talent .light], excludeTypes := [.equipment] }
  WTR.draftCard card [
    .triggered (.onDefendAttack (.attackSupertype (.talent .shadow))) false none none {
      body := .grant (.allMatchingCards lightCards) (.addDefense (.const 1)) .thisCombatChain } ]

/-- Defender of Daybreak, red. -/
def DTD_094_R : CardDef := { defenderOfDaybreak DTD_094_R_meta with status := .full }
/-- Defender of Daybreak, yellow. -/
def DTD_095_Y : CardDef := { defenderOfDaybreak DTD_095_Y_meta with status := .full }
/-- Defender of Daybreak, blue. -/
def DTD_096_B : CardDef := { defenderOfDaybreak DTD_096_B_meta with status := .full }

/-- Prism searches for a Figment when a Herald enters her Soul during an action phase and can awaken one. -/
def prismAwakening (base : CardDef) : CardDef :=
  let figment : CardFilter := { subtypes := [.figment] }
  let search := Effect.prim (.searchDeck .controller figment (some 1) .arena false none)
  WTR.draftCard base [
    .triggered (.onMatchingCardEnteredSoul { nameContains := some "Herald" } true) false none none {
      body := .may search .nop },
    .activated .instant true { resources := 2 } [{ cost := .banishCardsFromSoul 1 }] none false {
      targets := [{ kind := .permanent .controller, filter := figment }]
      body := .prim (.transform (.awaken (.slot 0))) }]

/-- Prism, Awakener of Sol. -/
def DTD_001 : CardDef := { prismAwakening DTD_001_meta with status := .full }

/-- Prism, Advent of Thrones. -/
def DTD_002 : CardDef := { prismAwakening DTD_002_meta with status := .full }

/-- Install the front's entry ability and the Angel's attack and optional Soul payment on its back. -/
def figmentAngel (base : CardDef) (entry : EffectDef) (reward : EffectDef) : CardDef :=
  let payment := Effect.banishChosen .controller .soul true .any reward.body .nop
  let angel := base.back.map fun face => { face with abilities := [
    .activated .action true { resources := 2, actionPoints := 1 } [] none false { body := .prim .allyAttack },
    .triggered .onAttack false none none { reward with body := payment }] }
  { WTR.draftCard base [.triggered .onEnterArena false none none entry] with back := angel }

/-- Figment of Erudition places a Ponder. Suraya can banish Soul to draw twice. -/
def DTD_005_Y : CardDef :=
  { figmentAngel DTD_005_Y_meta { body := .prim (.createToken .controller DYN.DYN_244.id 1) }
    { body := .prim (.draw .controller (.const 2)) } with status := .full }

/-- Choose one face-up banished card to conceal, optionally. -/
def archangelConceal (optional : Bool) : Effect :=
  .prim (.concealPublicCards (.choose { scope := .anyBanished, optional }))

/-- Figment of Judgment and Themis can turn a banished card face down. -/
def DTD_006_Y : CardDef :=
  { figmentAngel DTD_006_Y_meta { body := archangelConceal true } { body := archangelConceal false } with status := .full }

/-- Figment of Protection makes a Spectral Shield, and Aegis can make two when they attack. -/
def DTD_007_Y : CardDef :=
  let token := FabCards.MON.Meta.MON_104_meta.id
  { figmentAngel DTD_007_Y_meta { body := .prim (.createToken .controller token 1) }
    { body := .prim (.createToken .controller token 2) } with status := .full }

/-- Figment of Ravages and Sekem deal arcane damage to a declared hero or Ally. -/
def DTD_008_Y : CardDef :=
  let arcane (amount : Nat) : EffectDef :=
    { targets := [{ kind := .livingCard }], body := .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount)) }
  { figmentAngel DTD_008_Y_meta (arcane 1) (arcane 2) with status := .full }

/-- Figment of Rebirth can recover a yellow action. Avalon can recover any yellow card. -/
def DTD_009_Y : CardDef :=
  let action : CardFilter := { color := some .yellow, types := [.action] }
  let yellow : CardFilter := { color := some .yellow }
  { figmentAngel DTD_009_Y_meta { body := .prim (.putGraveyardCardOnDeck .controller action) }
    { body := .prim (.putGraveyardCardOnDeck .controller yellow (mayDecline := false)) } with status := .full }

/-- Figment of Tenacity gives the next attack Dominate. Metis can give it to all controlled attacks. -/
def DTD_010_Y : CardDef :=
  { figmentAngel DTD_010_Y_meta
    { body := .grant (.nextAttack .any) (.grantKeyword .dominate) .thisTurn }
    { body := .grant (.liveAttacks .any) (.grantKeyword .dominate) .thisTurn } with status := .full }

/-- Figment of Triumph and Victoria weaken opposing attack action cards. -/
def DTD_011_Y : CardDef :=
  let weaken (duration : Duration) : Effect :=
    .grant (.allOpposingMatchingCards .attackAction) (.addPower (.const (-1))) duration
  { figmentAngel DTD_011_Y_meta { body := weaken .thisTurn } { body := weaken .untilStartOfNextTurn } with status := .full }

/-- Figment of War makes Courage. Bellona can strengthen every controlled Angel. -/
def DTD_012_Y : CardDef :=
  { figmentAngel DTD_012_Y_meta { body := .prim (.createToken .controller DTD_232.id 1) }
    { body := .prim (.addCounterToControlledPermanent { subtypes := [.angel] } .plusOnePower 1 (every := true)) } with status := .full }

/-- Radiant Forcefield spends one soul card for each prevention and destroys itself when the soul is empty. -/
def DTD_081_Y : CardDef :=
  { WTR.draftCard DTD_081_Y_meta [
      .static_ none .self_ .mandatorySoulPrevention,
      .triggered .onOwnSoulEmpty false none none { body := .prim (.destroy .self_) } ]
    with status := .partial }

/-- Radiant equipment can banish itself and one card in its controller's Soul for a prevention shield. -/
def radiantEquipment (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false {} [{ cost := .banishSelf }, { cost := .banishCardsFromSoul 1 }]
    none false { body := .prim (.preventNextDamage .controller (.const 2) .thisTurn) }]

/-- Radiant View. -/
def DTD_075 : CardDef := { radiantEquipment DTD_075_meta with status := .full }

/-- Radiant Raiment. -/
def DTD_076 : CardDef := { radiantEquipment DTD_076_meta with status := .full }

/-- Radiant Touch. -/
def DTD_077 : CardDef := { radiantEquipment DTD_077_meta with status := .full }

/-- Radiant Flow. -/
def DTD_078 : CardDef := { radiantEquipment DTD_078_meta with status := .full }

/-- Vynnset feeds one hand card to a Runechant and can protect its next damage from prevention. -/
def vynnset (card : CardDef) : CardDef :=
  let shadowAction : CardFilter := { types := [.action], supertypes := [.talent .shadow], excludeSubtypes := [.attack] }
  let costly := Effect.seqL [
    .prim (.loseLife .controller (.const 1)),
    .grant (.player .controller) .nextRunechantDamageUnpreventable .thisTurn ]
  WTR.draftCard card [
    .triggered .onStartOfTurn false none none {
      body := .banishChosen .controller .hand false .any (.prim (.createToken .controller ARC.ARC_112.id 1)) .nop },
    .triggered (.onPlayCard shadowAction) false none none { body := .may costly .nop } ]

/-- Vynnset, Iron Maiden. -/
def DTD_133 : CardDef := { vynnset DTD_133_meta with status := .full }

/-- Vynnset. -/
def DTD_134 : CardDef := { vynnset DTD_134_meta with status := .full }

/-- Flail of Agony costs one life to swing and creates a Runechant on a hit. -/
def DTD_135 : CardDef :=
  { WTR.draftCard DTD_135_meta [
      .activated .action true { life := 1, actionPoints := 1 } [] none false { body := .prim .weaponAttack },
      .triggered .onHit false none none { body := .prim (.createToken .controller ARC.ARC_112.id 1) } ]
    with status := .full }

/-- Spoiled Skull grants one random targeted Action card permission to be played this turn. -/
def DTD_106 : CardDef :=
  { WTR.draftCard DTD_106_meta [.activated .action false { resources := 1 } [{ cost := .banishSelf }]
      none true { activationDistinctBanishedActions := some 3 }]
    with status := .partial }

/-- Grimoire of the Haunt can banish itself to create Eloquence. -/
def DTD_136 : CardDef :=
  { WTR.draftCard DTD_136_meta [.activated .instant false { resources := 1 } [{ cost := .banishSelf }]
      none false { body := .prim (.createToken .controller DTD_233.id 1) }]
    with status := .full }

/-- Prayer of Bellona strengthens the next attack and charges after a matching reveal. -/
def DTD_053_Y : CardDef :=
  { WTR.draftCard DTD_053_Y_meta [] (some { body := .seqL [
      .grant (.nextAttack .any) (.addPower (.const 2)) .thisTurn,
      .prim (.revealDeckTop (.takeMatchThenCharge { color := some .yellow })) ] }) with status := .full }

/-- Scepter of Pain creates a Runechant for each point its activated ability actually deals. -/
def DTD_210 : CardDef :=
  let previous : VarId := ⟨0⟩
  { WTR.draftCard DTD_210_meta [.activated .action true { resources := 2, actionPoints := 1 } [] none false {
      targets := [{ kind := .livingCard true }]
      body := .bindNumber previous .sourceArcaneDamage (.seqL [
        .prim (.dealDamageToLiving .arcane (.slot 0) (.const 1)),
        .prim (.createTokenAmount .controller ARC.runechantToken.id (.sourceArcaneDamageSince previous)) ]) }]
    with status := .full }

/-- Diadem of Dreamstate may buy a Ponder on its first qualifying Ward destruction of the turn. -/
def DTD_217 : CardDef :=
  let ward : CardFilter := { requiresWard := true, excludeTypes := [.token] }
  { WTR.draftCard DTD_217_meta [.triggered (.onSelfOrControlledDestroyed ward) true none none {
      body := .mayPayResources .controller 1 (.prim (.createToken .controller DYN.DYN_244.id 1)) }]
    with status := .full }

/-- Hold the Line prevents three damage if the attacking hero drew at least two cards this turn. -/
def DTD_228_B : CardDef :=
  { WTR.draftCard DTD_228_B_meta [] (some {
      body := .ifThen (.attackingHeroDrewCards 2)
        (.prim (.preventNextDamage .controller (.const 3) .thisTurn)) .nop })
    with status := .full }

/-- Diabolic Offering has both base combat values set by the controller's banish history. -/
def DTD_107_B : CardDef :=
  let stats := PropertyValue.ifBanishedSixPowerThisTurn 6 0
  { WTR.draftCard DTD_107_B_meta [
    .static_ none .self_ (.definePower stats), .static_ none .self_ (.defineDefense stats) ]
    with status := .full }

/-- Shaden Death Hydra deals less damage to its controller for each public Blood Debt card in banishment. -/
def DTD_108_Y : CardDef :=
  { WTR.draftCard DTD_108_Y_meta [.triggered .onAttack false none none {
      body := .prim (.dealDamage .generic .controller (.subtractBanishedWithKeyword 13 .bloodDebt)) } ]
    with status := .full }

/-- Lost in Thought finds an attack in the chosen hero's hand and gives that hero a Ponder. -/
def DTD_219_R : CardDef :=
  { WTR.draftCard DTD_219_R_meta [] (some {
    targets := [{ kind := .hero }]
    body := .prim (.inspectAndBottomHandCard (.ownerOfSlot 0) .attackAction (.revealForToken DYN.DYN_244.id)) })
    with status := .full }

/-- Luminaris gives one Angel attack or Herald attack action card Go Again. -/
def DTD_003 : CardDef :=
  let angel : CardFilter := { subtypes := [.angel] }
  let herald : CardFilter := { CardFilter.attackAction with nameContains := some "Herald" }
  { WTR.draftCard DTD_003_meta [
    .activated .instant true { resources := 2 } [] none false {
      targets := [{ kind := .attackMatching [herald] [angel] }]
      body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink } ] with status := .full }

/-- Empyrean Rapture discounts the first hero activation after a Herald enters Soul and can gain Ward. -/
def DTD_004 : CardDef :=
  { WTR.draftCard DTD_004_meta [
    .static_ none .self_ (.discountFirstHeroActivationAfterSoulEntry "Herald" 2),
    .activated .instant true { resources := 1 } [] none false {
      body := .grant .self_ (.grantKeyword (.ward 1)) .thisTurn } ] with status := .full }

/-- Poison the Well replaces the next hero life gain during this turn. -/
def DTD_231_B : CardDef :=
  { WTR.draftCard DTD_231_B_meta [] (some { body := .prim (.lifeGainEffect .installLossReplacement) })
    with status := .full }

/-- An action that shares its token through Unity. -/
def unityTokenAction (base : CardDef) (token : CardId) (body : Effect) (goAgain : Bool) : CardDef :=
  let card := WTR.defendTogether base [{ fromHand := true }] (.prim (.createTokensForHeroes token .chooseAny))
  { card with front := { card.front with
      keywords := if goAgain then card.front.keywords ++ [.goAgain] else card.front.keywords
      playEffect := some { body } } }

/-- Anthem of Spring strengthens the next attack action and shares Embodiment of Earth through Unity. -/
def DTD_196_B : CardDef :=
  { unityTokenAction DTD_196_B_meta ELE.ELE_109.id
      (.grant (.nextCardPlayed .attackAction) (.addPower (.const 1)) .thisTurn) true
    with status := .full }

/-- Northern Winds freezes a limited selection per hero and shares Spellbane Aegis through Unity. -/
def DTD_197_B : CardDef :=
  { unityTokenAction DTD_197_B_meta DYN.DYN_246.id (.prim (.freezeHero .controller (.equipmentItemsAndAllies))) false
    with status := .full }

/-- Call Down the Lightning gives attacks a damage trigger when defended by cards from hand. -/
def DTD_198_Y : CardDef :=
  let damage := Effect.prim (.dealDamage .generic .defendingHero (.const 1))
  { unityTokenAction DTD_198_Y_meta ELE.ELE_110.id
      (.grant (.allAttacks .any) (.grantTrigger .onDefendedFromHand none damage) .thisTurn) true
    with status := .full }

/-- Reality Refractor makes controlled Illusionist Auras five-power weapons in every phase. -/
def DTD_216 : CardDef :=
  { WTR.draftCard DTD_216_meta [MON.illusionistAuraWeapons 5 2 false true] with status := .full }

/-- An optional yellow Charge watches attack action card hits on the entire open chain. -/
def yellowChargeChainReward (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [] (some {
    extraCosts := [{ cost := .chargeHandCard, optional := true }]
    body := .ifThen (.chargedColorForPlay .yellow) (.onAttackActionHitsThisChain reward) .nop })

/-- Beckoning Light optionally recovers an attack action card on each qualifying hit. -/
def DTD_051_R : CardDef :=
  { yellowChargeChainReward DTD_051_R_meta (.prim (.putGraveyardCardOnDeck .controller .attackAction))
    with status := .full }

/-- Spirit of War creates Courage for each qualifying hit. -/
def DTD_052_R : CardDef :=
  { yellowChargeChainReward DTD_052_R_meta (.prim (.createToken .controller DTD_232.id 1)) with status := .full }

/-- United We Stand creates the Unity reward for the defending hero's moniker in individual formats. -/
def DTD_079_Y : CardDef :=
  let rewards := [("Boltyn", DTD_232.id), ("Bravo", WTR.WTR_075.id), ("Briar", ELE.ELE_109.id),
    ("Dorinthea", DTD_232.id), ("Lexi", ELE.ELE_110.id), ("Oldhim", DYN.DYN_246.id),
    ("Prism", MON.MON_104.id), ("Shiyana", DTD_233.id)]
  let body := Effect.seqL (rewards.map fun (hero, token) =>
    .ifThen (.heroNamed hero) (.prim (.createToken .controller token 1)) .nop)
  { WTR.defendTogether DTD_079_Y_meta [{ fromHand := true }] body with status := .full }

/-- Expendable Limbs preserves the exact qualifying random payment until the owner's next action phase. -/
def DTD_110_B : CardDef :=
  { handBanishPlay DTD_110_B_meta []
      (.prim (.banishedCardEffect (.allowCostCardsNextActionPhase { minPower := some 6 }))) with status := .full }

/-- Dig Up Dinner samples the graveyard before checking which attacks can be returned. -/
def DTD_202_B : CardDef :=
  { WTR.draftCard DTD_202_B_meta [] (some {
      body := .seqL [
        .prim (.shufflePublicCards (.sampleGraveyard 3 [] true) { CardFilter.attackAction with minPower := some 6 }),
        .prim (.banish .self_ false) ] }) with status := .full }

/-- Star Struck uses the combat damage dealt as the attack-power limit. -/
def DTD_203_Y : CardDef :=
  { WTR.draftCard DTD_203_Y_meta [
      .triggered .onCrush false none none { body := .prim (.attackHitReward .restrictNextTurnAttacks) },
      .triggered (.onDefendTogether [{ fromHand := true }]) false none none {
        body := .prim (.createTokensForHeroes WTR.WTR_075.id .chooseAny) } ] with status := .full }

/-- Decimator Great Axe targets a defender anywhere on the chain after its first non-equipment defense. -/
def DTD_205 : CardDef :=
  { WTR.draftCard DTD_205_meta [
      WTR.weaponAttackAbility 3,
      .triggered (.onDefendedBy .nonEquipment) true none none {
        targets := [{ kind := .cardDefendingAttack .any }]
        body := .grant (.obj (.slot 0)) .halveBaseDefenseRoundedUp .thisTurn } ] with status := .full }

/-- Chains of Mephetis survives one upkeep when played from banishment and replaces action-phase draws. -/
def DTD_170_B : CardDef :=
  let doom := CounterKind.named "Doom"
  let destroy := Effect.prim (.destroy .self_)
  let remove := Effect.prim (.removeCounter .self_ doom (.const 1))
  let upkeep := Effect.ifThen (.sourceCounterLt doom 1) destroy (.chooseOneL [remove, destroy])
  { WTR.draftCard DTD_170_B_meta [
      .static_ none .self_ .playableFromBanished,
      .static_ none .self_ (.entersWithBanishedPlayCounter doom),
      .static_ none .self_ .banishInsteadOfActionPhaseDraw,
      .triggered .onStartOfTurn false none none { body := upkeep } ] with status := .full }

/-- Warmonger's Diplomacy lets each hero choose war or peace for their next turn. -/
def DTD_230_B : CardDef :=
  { WTR.draftCard DTD_230_B_meta [] (some { body := .prim (.heroGroup .chooseActionCategoryNextTurn) }) with status := .full }

/-- Soulbond Resolve offers Charge when it defends and can prevent the first damage of the turn. -/
def DTD_047 : CardDef :=
  { WTR.draftCard DTD_047_meta [
      .triggered .onDefend false none none { body := .prim (.putHandCardIntoSoul true { countsAsCharge := true }) },
      .static_ (some .chargedThisTurn) .self_ (.preventFirstDamageEachTurn 1 true) ] with status := .full }

/-- Chorus of Ironsong strengthens Dawnblade's damage and shares Courage through Unity. -/
def DTD_208_Y : CardDef :=
  let dawnblade : CardFilter := { nameIn := ["Dawnblade", "Dawnblade, Resplendent"] }
  let effect : EffectDef := {
    targets := [{ kind := .anyWeapon, filter := dawnblade }]
    body := .seqL [
      .grant .targetedWeaponAttacks (.addPower (.const 1)) .thisTurn,
      .grant .targetedWeaponAttacks .forbidDamagePrevention .thisTurn ] }
  let card := WTR.defendTogether DTD_208_Y_meta [{ fromHand := true }]
    (.prim (.createTokensForHeroes DTD_232.id .chooseAny))
  { card with front := { card.front with playEffect := some effect }, status := .full }

/-- Blood Dripping Frenzy measures each card at the moment it is banished to pay. -/
def DTD_111_B : CardDef :=
  { WTR.draftCard DTD_111_B_meta [] (some {
      extraCosts := [{ cost := .banishEntireHand }]
      body := .seqL [
        .prim (.draw .controller (.banishedForPlayCount { keywords := [.bloodDebt] })),
        .grant (.allAttacks { anySupertypes := [.class_ .brute, .talent .shadow] })
          (.addPower (.banishedForPlayCount { minPower := some 6 })) .thisTurn ] }) with status := .full }

/-- Hack to Reality adds power to the next attack and destroys an eligible Aura on a hero hit. -/
def DTD_229_Y : CardDef :=
  let destroyAura := Effect.prim (.destroyCards .defendingHero .ownedAuraForHit)
  { WTR.draftCard DTD_229_Y_meta [] (some { body := .seqL [
      .grant (.nextAttack .any) (.addPower (.const 2)) .thisTurn,
      .onAttackHitThisTurn { hitsHero := true, includeFlickedDaggers := true } destroyAura ] })
    with status := .full }

/-- Numbskull keeps its printed resource cost to play, power, and defense in every zone. -/
def DTD_201_R : CardDef :=
  { WTR.draftCard DTD_201_R_meta [.static_ none .self_ .fixedCombatValues] with status := .full }

/-- Alluring Inducement copies a chosen revealed attack and shares Eloquence through Unity. -/
def DTD_215_Y : CardDef :=
  let unity := WTR.defendTogether DTD_215_Y_meta [{ fromHand := true }]
    (.prim (.createTokensForHeroes DTD_233.id .chooseAny))
  let copy := Ability.triggered .onAttack false none none {
    body := .prim (.revealHandSubset .defendingHero 0 false .copyRevealedAttack) }
  { unity with front := { unity.front with abilities := unity.front.abilities ++ [copy] }, status := .full }

/-- Lumina Lance banishes a soul card for each distinct mode and separately targeted Light attack. -/
def DTD_080_Y : CardDef :=
  let target := [{ kind := TargetKind.attackOnChainOrQueue, filter := { supertypes := [.talent .light] } }]
  let attack := ModScope.obj (.slot 0)
  let hit (body : Effect) := Effect.grant attack (.grantTrigger .onHit none body) .thisChainLink
  let play : EffectDef := {
    countedModes := some { payment := .banishSoul, repeatLimit := 1 }
    modes := [
      { label := some "Power", targets := target, body := .grant attack (.addPower (.const 2)) .thisChainLink },
      { label := some "Draw on hit", targets := target, body := hit (.prim (.draw .controller (.const 1))) },
      { label := some "Go Again on hit", targets := target,
        body := hit (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) } ] }
  { DTD_080_Y_meta with front := { DTD_080_Y_meta.front with playEffect := some play }, status := .partial }

/-- Morlock Hill offers to banish Minerva Themis when the next remaining damage would be lethal. -/
def DTD_209_B : CardDef :=
  { WTR.draftCard DTD_209_B_meta [] (some {
      body := .grant (.player .controller) (.preventNextLethalWithHeldCard "Minerva Themis") .thisTurn })
    with status := .partial }

/-- Implemented Dusk till Dawn card rules over the generated metadata. -/
def overrides : List CardDef := [DTD_215_Y, DTD_201_R, DTD_047, DTD_208_Y, DTD_229_Y, DTD_230_B, DTD_170_B,
  DTD_051_R, DTD_052_R, DTD_079_Y, DTD_110_B, DTD_111_B, DTD_202_B, DTD_203_Y, DTD_205, DTD_196_B, DTD_197_B, DTD_198_Y, DTD_216, DTD_231_B,
  DTD_107_B, DTD_108_Y,
  DTD_219_R,
  DTD_001, DTD_002, DTD_005_Y, DTD_006_Y, DTD_007_Y, DTD_008_Y,
  DTD_009_Y, DTD_010_Y, DTD_011_Y, DTD_012_Y,
  DTD_003, DTD_004,
  DTD_075, DTD_076, DTD_077, DTD_078, DTD_080_Y, DTD_133, DTD_134, DTD_135, DTD_136,
  DTD_053_Y, DTD_210, DTD_217,
  DTD_060_R, DTD_061_Y, DTD_062_B,
  DTD_228_B,
  DTD_094_R, DTD_095_Y, DTD_096_B,
  DTD_046,
  DTD_105, DTD_106, DTD_109_R,
  DTD_088_R, DTD_089_Y, DTD_090_B, DTD_100_R, DTD_101_Y, DTD_102_B,
  DTD_172_R, DTD_173_Y, DTD_174_B, DTD_187_R, DTD_188_Y, DTD_189_B, DTD_190_R, DTD_191_Y, DTD_192_B,
  DTD_081_Y, DTD_082_R, DTD_083_Y, DTD_084_B,
  DTD_000_Y, DTD_226_R, DTD_054_Y, DTD_055_Y, DTD_056_Y,
  DTD_169_R,
  DTD_164, DTD_165, DTD_166, DTD_167, DTD_168,
  DTD_142_B, DTD_171, DTD_193,
  DTD_140_R, DTD_141_R, DTD_149_R, DTD_150_Y, DTD_151_B,
  DTD_161_R, DTD_162_Y, DTD_163_B, DTD_233,
  DTD_069_R, DTD_070_Y, DTD_071_B,
  DTD_181_R, DTD_182_Y, DTD_183_B, DTD_184_R, DTD_185_Y, DTD_186_B,
  DTD_085_R, DTD_086_Y, DTD_087_B,
  DTD_199,
  DTD_227_R,
  DTD_212_R,
  DTD_200,
  DTD_175_R, DTD_176_Y, DTD_177_B, DTD_178_R, DTD_179_Y, DTD_180_B,
  DTD_112_R, DTD_113_Y, DTD_114_B,
  DTD_118_R, DTD_119_Y, DTD_120_B,
  DTD_124_R, DTD_125_Y, DTD_126_B,
  DTD_127_R, DTD_128_Y, DTD_129_B,
  DTD_130_R, DTD_131_Y, DTD_132_B,
  DTD_206,
  DTD_137_B, DTD_138_Y, DTD_139_R, DTD_143_R, DTD_144_Y, DTD_145_B, DTD_146_R, DTD_147_Y, DTD_148_B,
  DTD_218_R,
  DTD_072_R, DTD_073_Y, DTD_074_B,
  DTD_048_Y, DTD_049_Y, DTD_050_Y,
  DTD_057_R, DTD_058_Y, DTD_059_B,
  DTD_063_R, DTD_064_Y, DTD_065_B,
  DTD_066_R, DTD_067_Y, DTD_068_B,
  DTD_152_R, DTD_153_Y, DTD_154_B, DTD_155_R, DTD_156_Y, DTD_157_B,
  DTD_158_R, DTD_159_Y, DTD_160_B,
  DTD_032_R, DTD_033_Y, DTD_034_B, DTD_035_R, DTD_036_Y, DTD_037_B, DTD_038_R, DTD_039_Y, DTD_040_B, DTD_041_R, DTD_042_Y, DTD_043_B,
  DTD_091_R, DTD_092_Y, DTD_093_B, DTD_097_R, DTD_098_Y, DTD_099_B,
  DTD_115_R, DTD_116_Y, DTD_117_B, DTD_121_R, DTD_122_Y, DTD_123_B,
  DTD_207, DTD_209_B, DTD_211, DTD_213_R, DTD_222, DTD_223, DTD_224, DTD_225, DTD_232]

/-- Logical cards first printed in the Dusk till Dawn booster. -/
def dtdCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.DTD

end
