module

public import FabCards.ELE.Meta
public import FabCards.MON
public import FabCards.WTR

@[expose] public section

namespace FabCards.ELE

open Fab
open FabCards.ELE.Meta

/-- Each hero's reveal event offers a benefit. The landmark survives a turn with a qualifying gain. -/
def ELE_000 : CardDef :=
  { WTR.draftCard ELE_000_meta [
      .triggered .onHeroReveals false none none { modes := [
        { body := .prim (.gainResource .controller (.const 1)) },
        { body := .prim (.gainLife .controller (.const 1)) },
        { body := .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn },
        { body := .grant (.nextDefend { types := [.action] }) (.addDefense (.const 1)) .thisTurn } ] },
      .triggered .onEachEndPhase false none none {
        body := .ifThen .noCardEffectGainsThisTurn (.prim (.destroy .self_)) .nop } ]
    with status := .full }

/-- Attach the arsenal-dependent effect shared by the three print colors. -/
def lightningSurge (base : CardDef) : CardDef :=
  { base with
    front := { base.front with playEffect := some {
      body := .ifThen .playedFromArsenal (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) .nop } } }

/-- Red Lightning Surge. -/
def ELE_189_R : CardDef := { lightningSurge ELE_189_R_meta with status := .full }

/-- Yellow Lightning Surge. -/
def ELE_190_Y : CardDef := { lightningSurge ELE_190_Y_meta with status := .full }

/-- Blue Lightning Surge. -/
def ELE_191_B : CardDef := { lightningSurge ELE_191_B_meta with status := .full }

/-- Red Heaven's Claws. -/
def ELE_192_R : CardDef := { ELE_192_R_meta with status := .full }

/-- Yellow Heaven's Claws. -/
def ELE_193_Y : CardDef := { ELE_193_Y_meta with status := .full }

/-- Blue Heaven's Claws. -/
def ELE_194_B : CardDef := { ELE_194_B_meta with status := .full }

/-- Pay once per turn to deal one generic damage if Shock Striker hits a hero. -/
def shockStriker (base : CardDef) : CardDef :=
  let hit := Effect.prim (.dealDamage .generic .defendingHero (.const 1))
  WTR.draftCard base [.activated .instant true { resources := 2 } [] (some .sourceAttacking) false {
    body := .grant .self_ (.grantTrigger .onHitHero none hit) .thisChainLink }]

/-- Shock Striker, red. -/
def ELE_195_R : CardDef := { shockStriker ELE_195_R_meta with status := .full }

/-- Shock Striker, yellow. -/
def ELE_196_Y : CardDef := { shockStriker ELE_196_Y_meta with status := .full }

/-- Shock Striker, blue. -/
def ELE_197_B : CardDef := { shockStriker ELE_197_B_meta with status := .full }

/-- Rotten Old Buckler uses the standard off-hand defense and Blade Break rules. -/
def ELE_204 : CardDef := { ELE_204_meta with status := .full }

/-- Replace one hand card with a draw and the chosen deck position. -/
def ELE_233 : CardDef := { WTR.draftCard ELE_233_meta [
    .activated .instant false {} [{ cost := .destroySelf }] (some (.handCountEq 1)) false {
      body := .seqL [
        .prim (.draw .controller (.const 1)),
        .chooseOneL [.prim (.putHandOnDeck .controller .top), .prim (.putHandOnDeck .controller .bottom)]
          .controller ] } ] with status := .full }

/-- Deep Blue returns a hand card and destroys itself as costs before giving resources. -/
def ELE_234 : CardDef := { WTR.draftCard ELE_234_meta [
    .activated .action false { actionPoints := 1 }
      [{ cost := .putHandCardOnDeckBottom }, { cost := .destroySelf }] none true {
        body := .prim (.gainResource .controller (.const 3)) } ] with status := .full }

/-- Cracker Jax boosts the next attack action card. -/
def ELE_235 : CardDef :=
  { ELE_235_meta with
    front := { ELE_235_meta.front with
      abilities := [.activated .action false {} [{ cost := .destroySelf }] none true {
        body := .grant (.nextCardPlayed .attackAction) (.addPower (.const 1)) .thisTurn }] }
    status := .full }

/-- Red Autumn's Touch. -/
def ELE_128_R : CardDef := { ELE_128_R_meta with status := .full }

/-- Yellow Autumn's Touch. -/
def ELE_129_Y : CardDef := { ELE_129_Y_meta with status := .full }

/-- Blue Autumn's Touch. -/
def ELE_130_B : CardDef := { ELE_130_B_meta with status := .full }

/-- Red Winter's Grasp. -/
def ELE_160_R : CardDef := { ELE_160_R_meta with status := .full }

/-- Yellow Winter's Grasp. -/
def ELE_161_Y : CardDef := { ELE_161_Y_meta with status := .full }

/-- Blue Winter's Grasp. -/
def ELE_162_B : CardDef := { ELE_162_B_meta with status := .full }

/-- After a completed Fusion, Rejuvenate can also resolve at instant speed. -/
def rejuvenate (base : CardDef) (life : Int) : CardDef :=
  let card := WTR.draftCard base [] (some { body := .prim (.gainLife .controller (.const life)) })
  { card with front := { card.front with instantTiming := some .afterFusion } }

/-- Rejuvenate, red. -/
def ELE_106_R : CardDef := { rejuvenate ELE_106_R_meta 3 with status := .full }

/-- Rejuvenate, yellow. -/
def ELE_107_Y : CardDef := { rejuvenate ELE_107_Y_meta 2 with status := .full }

/-- Rejuvenate, blue. -/
def ELE_108_B : CardDef := { rejuvenate ELE_108_B_meta 1 with status := .full }

/-- Embodiment of Earth protects using non-attack actions until its controller's next action phase. -/
def ELE_109 : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { WTR.draftCard ELE_109_meta [
      .static_ none (.allMatching .controller nonAttack) (.addDefense (.const 1)),
      .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) }]
    with status := .full }

/-- Embodiment of Lightning grants Go Again to the attack action that consumes it. -/
def ELE_110 : CardDef :=
  { WTR.draftCard ELE_110_meta [.triggered .onPlayAttackAction false none none { body := .seqL [
      .prim (.destroy .self_), .grant (.obj .currentAttack) (.grantKeyword .goAgain) .thisChainLink ] }]
    with status := .full }

/-- Pulse of Volthaven buffs the next attack with any of its three eligible talents. -/
def ELE_112_R : CardDef :=
  let filter : CardFilter := { anySupertypes := [.talent .lightning, .talent .ice, .talent .elemental] }
  { WTR.draftCard ELE_112_R_meta [] (some {
      body := .grant (.nextAttack filter) (.addPower (.const 4)) .thisTurn }) with status := .full }

/-- Earthlore Surge, red. -/
def ELE_137_R : CardDef := { WTR.nextAttackCardPower ELE_137_R_meta .attackAction 5 with status := .full }

/-- Earthlore Surge, yellow. -/
def ELE_138_Y : CardDef := { WTR.nextAttackCardPower ELE_138_Y_meta .attackAction 4 with status := .full }

/-- Earthlore Surge, blue. -/
def ELE_139_B : CardDef := { WTR.nextAttackCardPower ELE_139_B_meta .attackAction 3 with status := .full }

/-- Burgeoning, red. -/
def ELE_134_R : CardDef :=
  { WTR.arsenalAttackPower ELE_134_R_meta 1 with status := .full }

/-- Burgeoning, yellow. -/
def ELE_135_Y : CardDef :=
  { WTR.arsenalAttackPower ELE_135_Y_meta 1 with status := .full }

/-- Burgeoning, blue. -/
def ELE_136_B : CardDef :=
  { WTR.arsenalAttackPower ELE_136_B_meta 1 with status := .full }

/-- Blink gains an action point when its controller is in their action phase. -/
def ELE_176_B : CardDef := { WTR.draftCard ELE_176_B_meta [] (some {
    body := .prim (.gainAP .controller (.const 1)) }) with status := .full }

/-- Titan's Fist checks the printed resource cost of each card in its controller's pitch. -/
def ELE_202 : CardDef := { WTR.draftCard ELE_202_meta [
    WTR.weaponAttackAbility 3,
    .static_ (some (.zoneCountGe .controller .pitch { minCost := some 3 } 1))
      .self_ (.addPower (.const 1)) ] with status := .full }

/-- Allow the hit hero to pay resources instead of discarding a card. -/
def frostFang (base : CardDef) : CardDef :=
  let discard := Effect.prim (.discardChoice .defendingHero .any (.const 1))
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .unlessPayResources .defendingHero 2 discard }]

/-- Give the next action card of sufficient base cost Go Again. -/
def flashAction (base : CardDef) (floor : Nat) : CardDef :=
  let filter : CardFilter := { types := [.action], minCost := some floor }
  WTR.draftCard base [] (some {
    body := .grant (.nextCardPlayed filter) (.grantKeyword .goAgain) .thisTurn })

/-- Frost Fang, red. -/
def ELE_148_R : CardDef :=
  { frostFang ELE_148_R_meta with status := .full }

/-- Frost Fang, yellow. -/
def ELE_149_Y : CardDef :=
  { frostFang ELE_149_Y_meta with status := .full }

/-- Frost Fang, blue. -/
def ELE_150_B : CardDef :=
  { frostFang ELE_150_B_meta with status := .full }

/-- Flash, red. -/
def ELE_177_R : CardDef :=
  { flashAction ELE_177_R_meta 0 with status := .full }

/-- Flash, yellow. -/
def ELE_178_Y : CardDef :=
  { flashAction ELE_178_Y_meta 1 with status := .full }

/-- Flash, blue. -/
def ELE_179_B : CardDef :=
  { flashAction ELE_179_B_meta 2 with status := .full }

/-- Frostbite taxes payments until one of its own destruction triggers resolves. -/
def ELE_111 : CardDef :=
  let destroy : EffectDef := { body := .prim (.destroy .self_) }
  { WTR.draftCard ELE_111_meta [
      .static_ none (.player .controller) (.addPaymentCost 1),
      .triggered (.onPlayCard .any) false none none destroy,
      .triggered .onActivateAbility false none none destroy,
      .triggered .onStartOfEndPhase false none none destroy ]
    with status := .full }

/-- The Earth and Ice cards pitched for the same Defense Reaction activate independent effects. -/
def oldhim (base : CardDef) : CardDef :=
  let pitched (talent : Talent) := Condition.pitchedForCurrentPlay { supertypes := [.talent talent] }
  let effect := Effect.seqL [
    .ifThen (pitched .earth) (.prim (.preventNextDamage .controller (.const 2) .thisTurn)) .nop,
    .ifThen (pitched .ice) (.prim (.putHandOnDeck .attackingHero .top)) .nop ]
  WTR.draftCard base [.activated .defenseReaction true { resources := 3 } [] none false { body := effect }]

/-- Oldhim, Grandfather of Eternity. -/
def ELE_001 : CardDef := { oldhim ELE_001_meta with status := .full }

/-- Oldhim, young hero. -/
def ELE_002 : CardDef := { oldhim ELE_002_meta with status := .full }

/-- When this attack is paid with Ice, it gains a Frostbite trigger for a successful hero hit. -/
def ELE_003 : CardDef :=
  let ice : CardFilter := { supertypes := [.talent .ice] }
  let hit := Effect.prim (.createToken .defendingHero ELE_111.id 1)
  { WTR.draftCard ELE_003_meta [
      .activated .action true { resources := 3 } [] none false { body := .prim .weaponAttack },
      .static_ (some (.pitchedForCurrentPlay ice)) .self_ (.grantTrigger .onHitHero none hit) ] with status := .full }

/-- Icy Encounter creates Frostbite under the hero hit by the attack. -/
def icyEncounter (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none {
    body := .prim (.createToken .defendingHero ELE_111.id 1) }]

/-- Icy Encounter, red. -/
def ELE_157_R : CardDef := { icyEncounter ELE_157_R_meta with status := .full }

/-- Icy Encounter, yellow. -/
def ELE_158_Y : CardDef := { icyEncounter ELE_158_Y_meta with status := .full }

/-- Icy Encounter, blue. -/
def ELE_159_B : CardDef := { icyEncounter ELE_159_B_meta with status := .full }

/-- Break Ground can trade one arsenal card for a draw on attack. -/
def breakGround (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none { body := .prim (.privateCardMove .cycleArsenal) }]

/-- Break Ground, red. -/
def ELE_131_R : CardDef := { breakGround ELE_131_R_meta with status := .full }

/-- Break Ground, yellow. -/
def ELE_132_Y : CardDef := { breakGround ELE_132_Y_meta with status := .full }

/-- Break Ground, blue. -/
def ELE_133_B : CardDef := { breakGround ELE_133_B_meta with status := .full }

/-- Strengthen the next arrow attack and optionally reload into an empty arsenal. -/
def overFlex (base : CardDef) (power : Int) : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack arrow) (.addPower (.const power)) .thisTurn,
    .prim (.reload .controller) ] })

/-- Over Flex, red. -/
def ELE_219_R : CardDef := { overFlex ELE_219_R_meta 4 with status := .full }

/-- Over Flex, yellow. -/
def ELE_220_Y : CardDef := { overFlex ELE_220_Y_meta 3 with status := .full }

/-- Over Flex, blue. -/
def ELE_221_B : CardDef := { overFlex ELE_221_B_meta 2 with status := .full }

/-- Seek and Destroy strengthens the next arrow and clears the hit hero's cards in their next end phase. -/
def ELE_215_R : CardDef :=
  let arrow : CardFilter := { subtypes := [.arrow] }
  let cleanup := Effect.onPlayerEndPhase .defendingHero (.seqL [
    .prim (.discardHand .defendingHero), .prim (.destroyArsenal .defendingHero) ])
  { WTR.draftCard ELE_215_R_meta [] (some { body := .seqL [
      .grant (.nextAttack arrow) (.addPower (.const 3)) .thisTurn,
      .grant (.nextAttack arrow) (.grantTrigger .onHitHero none cleanup) .thisTurn ] }) with status := .full }

/-- Prepare a Guardian attack with power, dominate, and a two-card discard on a hero hit. -/
def ELE_205_B : CardDef :=
  let guardian : CardFilter := { supertypes := [.class_ .guardian] }
  let next := ModScope.nextAttack guardian
  let hit := Effect.prim (.discardChoice .defendingHero .any (.const 2))
  { WTR.draftCard ELE_205_B_meta [] (some { body := .seqL [
      .grant next (.addPower (.const 1)) .thisTurn,
      .grant next (.grantKeyword .dominate) .thisTurn,
      .grant next (.grantTrigger .onHitHero none hit) .thisTurn ] }) with status := .full }

/-- Embolden draws with another non-token aura and prepares a future Guardian attack action. -/
def embolden (base : CardDef) (power : Int) : CardDef :=
  let aura : CardFilter := { subtypes := [.aura], excludeTypes := [.token] }
  let guardian := { CardFilter.attackAction with supertypes := [.class_ .guardian] }
  WTR.draftCard base [
    .triggered .onEnterArena false none none {
      body := .ifThen (.controlsOtherPermanent aura) (.prim (.draw .controller (.const 1))) .nop },
    .triggered .onStartOfActionPhase false none none { body := .seqL [
      .prim (.destroy .self_),
      .grant (.nextCardPlayed guardian) (.addPower (.const power)) .thisTurn ] } ]

/-- Embolden, red. -/
def ELE_206_R : CardDef := { embolden ELE_206_R_meta 5 with status := .full }

/-- Embolden, yellow. -/
def ELE_207_Y : CardDef := { embolden ELE_207_Y_meta 4 with status := .full }

/-- Embolden, blue. -/
def ELE_208_B : CardDef := { embolden ELE_208_B_meta 3 with status := .full }

/-- Supply a keyword and a hit ability as long as the attack exceeds its base power. -/
def attackAboveBasePower (base : CardDef) (keyword : KeywordInst) (heroOnly : Bool) (hit : Effect) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ (.grantKeywordAboveBasePower keyword),
    .triggered (.onHitAboveBasePower heroOnly) false none none { body := hit } ]

/-- Thump gains Dominate and forces the hit hero to discard when its power is above base. -/
def thump (base : CardDef) : CardDef :=
  attackAboveBasePower base .dominate true (.prim (.discardChoice .defendingHero .any (.const 1)))

/-- Thump, red. -/
def ELE_209_R : CardDef := { thump ELE_209_R_meta with status := .full }

/-- Thump, yellow. -/
def ELE_210_Y : CardDef := { thump ELE_210_Y_meta with status := .full }

/-- Thump, blue. -/
def ELE_211_B : CardDef := { thump ELE_211_B_meta with status := .full }

/-- Bolt'n' Shot gains Go Again and reloads on a hit when its power is above base. -/
def boltNShot (base : CardDef) : CardDef :=
  attackAboveBasePower base .goAgain false (.prim (.reload .controller))

/-- Bolt'n' Shot, red. -/
def ELE_216_R : CardDef := { boltNShot ELE_216_R_meta with status := .full }

/-- Bolt'n' Shot, yellow. -/
def ELE_217_Y : CardDef := { boltNShot ELE_217_Y_meta with status := .full }

/-- Bolt'n' Shot, blue. -/
def ELE_218_B : CardDef := { boltNShot ELE_218_B_meta with status := .full }

/-- Materialize a single-talent Fusion as an optional public reveal (CR 8.3.17). -/
def singleTalentFusion (base : CardDef) (talent : Talent) (abilities : List Ability)
    (body : Effect := .nop) (targets : List TargetSpec := []) : CardDef :=
  WTR.draftCard base abilities (some {
    extraCosts := [{ cost := .singleFusion talent, optional := true }]
    body, targets })

/-- Endless Winter observes newly defending cards and later paid activations. -/
def ELE_004_R : CardDef :=
  { singleTalentFusion ELE_004_R_meta .ice [
      .triggered .onEachDefendingCard false none (some (.fusedWith .ice)) {
        body := .prim (.createToken .defendingHero ELE_111.id 1) },
      .triggered .onHitHero false none none {
        body := .prim (.tokenForAbilityActivations .defendingHero ELE_111.id) } ]
    with status := .full }

/-- Lexi checks both talents of the card turned face up to pay for her activation. -/
def lexiArsenal (base : CardDef) : CardDef :=
  let revealed (talent : Talent) : Condition := .turnedArsenalCardMatches { supertypes := [.talent talent] }
  let frost := Effect.prim (.createToken (.ownerOfSlot 0) ELE_111.id 1)
  WTR.draftCard base [
    .activated .action true { actionPoints := 1 } [{ cost := .turnArsenalFaceUp }] none true {
      targets := [{ kind := .hero }],
      body := .seqL [
        .ifThen (revealed .lightning) (.grant (.nextAttack .any) (.grantKeyword .goAgain) .thisTurn) .nop,
        .ifThen (revealed .ice) (.ifThen (.heroInGame (.ownerOfSlot 0)) frost .nop) .nop ] }]

/-- Lexi, Livewire (adult). -/
def ELE_031 : CardDef := { lexiArsenal ELE_031_meta with status := .full }

/-- Lexi (young). -/
def ELE_032 : CardDef := { lexiArsenal ELE_032_meta with status := .full }

/-- Shiver and Voltaire give the chosen arrow a mode after loading it. -/
def arrowLoadingBow (base : CardDef) (keyword : KeywordInst) (limit : Nat) : CardDef :=
  { base with
    front := { base.front with
      activationLimits := [(0, limit)]
      abilities := [.activated .instant false { resources := 1 } [] none false {
        body := .prim (.loadArrowWithBonus keyword) }] } }

/-- Shiver loads a +1 power or dominate arrow once per turn. -/
def ELE_033 : CardDef := { arrowLoadingBow ELE_033_meta .dominate 1 with status := .full }

/-- Voltaire loads a +1 power or Go Again arrow twice per turn. -/
def ELE_034 : CardDef := { arrowLoadingBow ELE_034_meta .goAgain 2 with status := .full }

/-- The attack that hits a hero deals a separate instance of generic damage. -/
def damageOnHeroHit (filter : CardFilter) (controllerOnly once : Bool) (amount : Nat) : Effect :=
  .onAttackHitThisTurn { filter, hitsHero := true, controllerOnly, once, damageFromAttack := true }
    (.prim (.dealDamage .generic .defendingHero (.const amount)))

/-- Awakening creates Seismic Surges and uses the resulting count to search for an attack. -/
def ELE_006_B : CardDef :=
  let tokens := WTR.WTR_075
  let surgeCount := NumExpr.zoneCountPlus .controller .arena { nameIn := [tokens.front.name], types := [.token] } 0
  let guardian := { CardFilter.attackAction with supertypes := [.class_ .guardian] }
  { singleTalentFusion ELE_006_B_meta .earth [] (.seqL [
      .ifThen (.fusedWith .earth) (.prim (.createTokenForLifeDifference tokens.id 2))
        (.prim (.createTokenForLifeDifference tokens.id 1)),
      .prim (.searchDeck .controller guardian (some 1) .hand true none (maxCost := some surgeCount)) ])
    with status := .full }

/-- Force of Nature draws after empowered attack action hits and can enhance the next attack. -/
def ELE_066_B : CardDef :=
  let watch : DelayedAttackHit := { filter := .attackAction, once := false, requirePowerAboveBase := true }
  let buff := Effect.grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn
  { singleTalentFusion ELE_066_B_meta .earth [] (.seqL [
      .onAttackHitThisTurn watch (.prim (.draw .controller (.const 1))),
      .ifThen (.fusedWith .earth) buff .nop ])
    with status := .full }

/-- Ice Storm strengthens the next arrow and, when fused, rewards each damage event it causes. -/
def ELE_037_R : CardDef :=
  let next := ModScope.nextAttack { subtypes := [.arrow] }
  let hit := Effect.prim (.dealDamage .generic .defendingHero (.const 1))
  let frost := Effect.prim (.createTokenForAttackDamage .defendingHero ELE_111.id)
  { WTR.draftCard ELE_037_R_meta [] (some {
      extraCosts := [{ cost := .fusion { talents := [.ice, .lightning], requiresAll := true }, optional := true }]
      body := .seqL [
        .grant next (.addPower (.const 3)) .thisTurn,
        .ifThen .additionalCostPaid (.seqL [
          .grant next (.grantTrigger .onHitHero none hit) .thisTurn,
          .grant next (.grantTrigger (.onDealDamage 1 true) none frost) .thisTurn ]) .nop ] })
    with status := .full }

/-- Fused Snap Shot grants one extra instant-speed use to every bow ability this turn. -/
def snapShot (base : CardDef) : CardDef :=
  singleTalentFusion base .lightning [.triggered .onAttack false none none {
    body := .ifThen (.fusedWith .lightning)
      (.grant (.player .controller) .extraBowInstantActivation .thisTurn) .nop }]

/-- Snap Shot, red. -/
def ELE_041_R : CardDef := { snapShot ELE_041_R_meta with status := .full }

/-- Snap Shot, yellow. -/
def ELE_042_Y : CardDef := { snapShot ELE_042_Y_meta with status := .full }

/-- Snap Shot, blue. -/
def ELE_043_B : CardDef := { snapShot ELE_043_B_meta with status := .full }

/-- A fused Buzz Bolt prepares extra damage from every later attack that hits a hero this turn. -/
def buzzBolt (base : CardDef) : CardDef :=
  singleTalentFusion base .lightning [.triggered .onAttack false none none {
    body := .ifThen (.fusedWith .lightning) (damageOnHeroHit .any false false 1) .nop }]

/-- Buzz Bolt, red. -/
def ELE_047_R : CardDef := { buzzBolt ELE_047_R_meta with status := .full }

/-- Buzz Bolt, yellow. -/
def ELE_048_Y : CardDef := { buzzBolt ELE_048_Y_meta with status := .full }

/-- Buzz Bolt, blue. -/
def ELE_049_B : CardDef := { buzzBolt ELE_049_B_meta with status := .full }

/-- A fused arrow can observe every attack's damage to a hero for the rest of the turn. -/
def iceArrowDamageWatch (base : CardDef) (body : Effect) : CardDef :=
  singleTalentFusion base .ice [.triggered .onAttack false none none {
    body := .ifThen (.fusedWith .ice) (.onHeroDamageThisTurn .eachAttack body) .nop }]

/-- Each damage event observed by Blizzard Bolt gives the damaged hero one Frostbite. -/
def blizzardBolt (base : CardDef) : CardDef :=
  iceArrowDamageWatch base (.prim (.createToken .defendingHero ELE_111.id 1))

/-- Blizzard Bolt, red. -/
def ELE_044_R : CardDef := { blizzardBolt ELE_044_R_meta with status := .full }

/-- Blizzard Bolt, yellow. -/
def ELE_045_Y : CardDef := { blizzardBolt ELE_045_Y_meta with status := .full }

/-- Blizzard Bolt, blue. -/
def ELE_046_B : CardDef := { blizzardBolt ELE_046_B_meta with status := .full }

/-- Each hero damaged under Chilling Icevein may pay instead of discarding. -/
def chillingIcevein (base : CardDef) : CardDef :=
  iceArrowDamageWatch base (.unlessPayResources .defendingHero 1
    (.prim (.discardChoice .defendingHero .any (.const 1))))

/-- Chilling Icevein, red. -/
def ELE_050_R : CardDef := { chillingIcevein ELE_050_R_meta with status := .full }

/-- Chilling Icevein, yellow. -/
def ELE_051_Y : CardDef := { chillingIcevein ELE_051_Y_meta with status := .full }

/-- Chilling Icevein, blue. -/
def ELE_052_B : CardDef := { chillingIcevein ELE_052_B_meta with status := .full }

/-- A fused Frazzle increases each positive damage event from an attack this turn. -/
def frazzle (base : CardDef) : CardDef :=
  singleTalentFusion base .lightning [.triggered .onAttack false none none {
    body := .ifThen (.fusedWith .lightning)
      (.grant (.allMatchingCards .any) (.addDamageFromMatching 1 (attacksOnly := true)) .thisTurn) .nop }]

/-- Frazzle, red. -/
def ELE_059_R : CardDef := { frazzle ELE_059_R_meta with status := .full }

/-- Frazzle, yellow. -/
def ELE_060_Y : CardDef := { frazzle ELE_060_Y_meta with status := .full }

/-- Frazzle, blue. -/
def ELE_061_B : CardDef := { frazzle ELE_061_B_meta with status := .full }

/-- A fused Blossoming Spellblade recovers a non-attack action for each qualifying damage event. -/
def ELE_064_R : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let arcane := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))
  { WTR.draftCard ELE_064_R_meta [
      .triggered .onAttack false none none {
        targets := [{ kind := .hero }], body := .ifThen .additionalCostPaid arcane .nop },
      .triggered .onDealDamageToOpponent false none (some .additionalCostPaid) {
        body := .prim (.banishGraveyardToPlayAsInstant nonAttack) } ] (some {
      extraCosts := [{ cost := .fusion { talents := [.earth, .lightning], requiresAll := true }, optional := true }] })
    with status := .full }

/-- A fused Flicker Wisp increases damage from controlled action card effects, including its own. -/
def ELE_065_Y : CardDef :=
  let actions : CardFilter := { types := [.action] }
  let bonus := Effect.grant (.allMatching .controller actions) (.addDamageFromMatching 1 (some .arcane)) .thisTurn
  { singleTalentFusion ELE_065_Y_meta .lightning []
      (.seqL [
        .ifThen (.fusedWith .lightning) bonus .nop,
        .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) ])
      [{ kind := .hero }] with status := .full }

/-- Ball Lightning increases damage from Lightning or Elemental actions on the same combat chain. -/
def ballLightning (base : CardDef) : CardDef :=
  let matching : CardFilter := { types := [.action], anySupertypes := [.talent .lightning, .talent .elemental] }
  WTR.draftCard base [.static_ none (.allMatchingCards matching) (.addDamageFromMatching 1)]

/-- Ball Lightning, red. -/
def ELE_186_R : CardDef := { ballLightning ELE_186_R_meta with status := .full }

/-- Ball Lightning, yellow. -/
def ELE_187_Y : CardDef := { ballLightning ELE_187_Y_meta with status := .full }

/-- Ball Lightning, blue. -/
def ELE_188_B : CardDef := { ballLightning ELE_188_B_meta with status := .full }

/-- Pulse of Candlehold orders up to two matching graveyard cards on top, then banishes itself. -/
def ELE_113_Y : CardDef :=
  let filter : CardFilter :=
    { types := [.action], anySupertypes := [.talent .lightning, .talent .earth, .talent .elemental] }
  { WTR.draftCard ELE_113_Y_meta [] (some {
      targets := [{ kind := .cardInZone .controller .graveyard, filter, minCount := 0, maxCount := some 2 }]
      body := .seqL [.prim (.putDeclaredGraveyardOnDeckTop filter), .prim (.banish .self_ false)] })
    with status := .full }

/-- Pulse of Isenloft raises the defense of defending action cards with a matching talent. -/
def ELE_114_B : CardDef :=
  let filter : CardFilter :=
    { types := [.action], anySupertypes := [.talent .earth, .talent .ice, .talent .elemental] }
  { WTR.draftCard ELE_114_B_meta [] (some {
      body := .grant (.matchingDefenders filter) (.addDefense (.const 1)) .thisTurn }) with status := .full }

/-- Crown of Seeds pays with a face-down arsenal card before drawing and applying prevention. -/
def ELE_115 : CardDef :=
  { WTR.draftCard ELE_115_meta [
      .activated .instant true { resources := 1 } [{ cost := .putArsenalCardOnDeckBottom true }] none false {
        body := .seqL [.prim (.draw .controller (.const 1)),
          .prim (.preventNextDamage .controller (.const 1) .thisTurn)] } ] with status := .full }

/-- Sacrifice Plume of Evergrowth to recover a declared Earth action or instant. -/
def ELE_116 : CardDef :=
  let filter : CardFilter := { anyTypes := [.action, .instant], supertypes := [.talent .earth] }
  { WTR.draftCard ELE_116_meta [
      .activated .instant false { resources := 3 } [{ cost := .destroySelf }] none false {
        targets := [{ kind := .cardInZone .controller .graveyard, filter }]
        body := .prim (.moveCard (.slot 0) .hand .top false) } ] with status := .full }

/-- Channel adds a flow counter before choosing whether to keep the aura. -/
def channelMaintenance (tag : Supertype) : Ability :=
  .triggered .onStartOfEndPhase false none none {
    body := .seqL [.prim (.addCounter .self_ (.named "flow") (.const 1)), .prim (.payChannel tag)] }

/-- Channel Mount Heroic supplies a live power bonus to controlled attack action cards. -/
def ELE_117_R : CardDef :=
  { WTR.draftCard ELE_117_R_meta [
      .static_ none (.allMatching .controller .attackAction) (.addPower (.const 3)),
      channelMaintenance (.talent .earth) ] with status := .full }

/-- Tome of Harvests draws three cards after paying with an arsenal card. -/
def ELE_118_B : CardDef :=
  { WTR.draftCard ELE_118_B_meta [] (some {
      extraCosts := [{ cost := .putArsenalCardOnDeckBottom }]
      body := .prim (.draw .controller (.const 3)) }) with status := .full }

/-- Channel Lake Frigid taxes opposing card plays and activations while the aura remains. -/
def ELE_146_B : CardDef :=
  { WTR.draftCard ELE_146_B_meta [
      .static_ none .self_ (.addOpposingPaymentCost 1),
      channelMaintenance (.talent .ice) ] with status := .full }

/-- Blizzard removes Go Again from the declared attack unless its controller pays. -/
def ELE_147_B : CardDef :=
  { WTR.draftCard ELE_147_B_meta [] (some {
      targets := [{ kind := .attackOnChainOrQueue }]
      body := .unlessPayResources (.ownerOfSlot 0) 2
        (.grant (.obj (.slot 0)) .cantGainGoAgain .thisChainLink) }) with status := .full }

/-- Mark of Lightning can be sacrificed so that the defended attack deals one generic damage. -/
def ELE_174 : CardDef :=
  let matching : CardFilter := { anySupertypes := [.talent .lightning, .talent .elemental] }
  let damage := Effect.prim (.dealDamage .generic .defendingHero (.const 1))
  let body := Effect.ifThen .sourceInArena (.may (.destroyThen .self_ damage) .nop) .nop
  { WTR.draftCard ELE_174_meta [
      .triggered (.onControlledAttackDefendedFromHand matching) false none none { body } ]
    with status := .full }

/-- Channel Thunder Steppe lets the controller pay to give each action card Go Again. -/
def ELE_175_Y : CardDef :=
  { WTR.draftCard ELE_175_Y_meta [
      .triggered (.onPlayCard { types := [.action] }) false none none {
        body := .mayPayResources .controller 1 (.grant .playedCard (.grantKeyword .goAgain) .thisTurn) },
      channelMaintenance (.talent .lightning) ] with status := .full }

/-- Shock Charmers can prepare multiple separate rewards for the same hit. -/
def ELE_173 : CardDef :=
  { WTR.draftCard ELE_173_meta [.activated .instant false { resources := 2 } [] none false {
      body := damageOnHeroHit .attackAction true true 1 }] with status := .full }

/-- Electrify observes the next attack action card hit and draws only from arsenal. -/
def electrify (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    damageOnHeroHit .attackAction false true amount,
    .ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop ] })

/-- Electrify, red. -/
def ELE_198_R : CardDef := { electrify ELE_198_R_meta 3 with status := .full }

/-- Electrify, yellow. -/
def ELE_199_Y : CardDef := { electrify ELE_199_Y_meta 2 with status := .full }

/-- Electrify, blue. -/
def ELE_200_B : CardDef := { electrify ELE_200_B_meta 1 with status := .full }

/-- A fused attack has its printed continuous modifier for the duration of that attack. -/
def fusedAttack (base : CardDef) (talent : Talent) (modifier : ContinuousMod) : CardDef :=
  singleTalentFusion base talent [.static_ (some .additionalCostPaid) .self_ modifier]

/-- A fused Explosive Growth strengthens every attack on the chain for each damage event it causes. -/
def explosiveGrowth (base : CardDef) : CardDef :=
  singleTalentFusion base .earth [
    .triggered .onAttack false none none {
      targets := [{ kind := .hero }],
      body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) },
    .triggered (.onDealDamage 1 false) false none (some (.fusedWith .earth)) {
      body := .grant .chainAttacks (.addPower (.const 1)) .thisCombatChain } ]

/-- Explosive Growth, red. -/
def ELE_067_R : CardDef := { explosiveGrowth ELE_067_R_meta with status := .full }

/-- Explosive Growth, yellow. -/
def ELE_068_Y : CardDef := { explosiveGrowth ELE_068_Y_meta with status := .full }

/-- Explosive Growth, blue. -/
def ELE_069_B : CardDef := { explosiveGrowth ELE_069_B_meta with status := .full }

/-- Bramble Spark supplies an arcane trigger and, if fused, boosts the same next attack action card. -/
def brambleSpark (base : CardDef) (power : Int) : CardDef :=
  let upcoming := ModScope.nextCardPlayed .attackAction
  let arcane := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))
  singleTalentFusion base .earth [] (.seqL [
    .grant upcoming (.grantTrigger .onAttack none arcane [{ kind := .hero }]) .thisTurn,
    .ifThen (.fusedWith .earth) (.grant upcoming (.addPower (.const power)) .thisTurn) .nop ])

/-- Bramble Spark, red. -/
def ELE_085_R : CardDef := { brambleSpark ELE_085_R_meta 3 with status := .full }

/-- Bramble Spark, yellow. -/
def ELE_086_Y : CardDef := { brambleSpark ELE_086_Y_meta 2 with status := .full }

/-- Bramble Spark, blue. -/
def ELE_087_B : CardDef := { brambleSpark ELE_087_B_meta 1 with status := .full }

/-- A fused defense reaction's power-up follows the card onto the combat chain. -/
def fusedDefense (base : CardDef) : CardDef :=
  singleTalentFusion base .earth [] (.ifThen .additionalCostPaid
    (.grant .self_ (.addDefense (.const 2)) .thisChainLink) .nop)

/-- Turn Timber, red. -/
def ELE_010_R : CardDef :=
  { fusedDefense ELE_010_R_meta with status := .full }

/-- Turn Timber, yellow. -/
def ELE_011_Y : CardDef :=
  { fusedDefense ELE_011_Y_meta with status := .full }

/-- Turn Timber, blue. -/
def ELE_012_B : CardDef :=
  { fusedDefense ELE_012_B_meta with status := .full }

/-- Glacial Footsteps, red. -/
def ELE_016_R : CardDef :=
  { fusedAttack ELE_016_R_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Glacial Footsteps, yellow. -/
def ELE_017_Y : CardDef :=
  { fusedAttack ELE_017_Y_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Glacial Footsteps, blue. -/
def ELE_018_B : CardDef :=
  { fusedAttack ELE_018_B_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Dazzling Crescendo, red. -/
def ELE_053_R : CardDef :=
  { fusedAttack ELE_053_R_meta .lightning (.grantKeyword .goAgain) with status := .full }

/-- Dazzling Crescendo, yellow. -/
def ELE_054_Y : CardDef :=
  { fusedAttack ELE_054_Y_meta .lightning (.grantKeyword .goAgain) with status := .full }

/-- Dazzling Crescendo, blue. -/
def ELE_055_B : CardDef :=
  { fusedAttack ELE_055_B_meta .lightning (.grantKeyword .goAgain) with status := .full }

/-- Flake Out, red. -/
def ELE_056_R : CardDef :=
  { fusedAttack ELE_056_R_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Flake Out, yellow. -/
def ELE_057_Y : CardDef :=
  { fusedAttack ELE_057_Y_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Flake Out, blue. -/
def ELE_058_B : CardDef :=
  { fusedAttack ELE_058_B_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Entwine Earth, red. -/
def ELE_094_R : CardDef :=
  { fusedAttack ELE_094_R_meta .earth (.addPower (.const 2)) with status := .full }

/-- Entwine Earth, yellow. -/
def ELE_095_Y : CardDef :=
  { fusedAttack ELE_095_Y_meta .earth (.addPower (.const 2)) with status := .full }

/-- Entwine Earth, blue. -/
def ELE_096_B : CardDef :=
  { fusedAttack ELE_096_B_meta .earth (.addPower (.const 2)) with status := .full }

/-- Entwine Ice, red. -/
def ELE_097_R : CardDef :=
  { fusedAttack ELE_097_R_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Entwine Ice, yellow. -/
def ELE_098_Y : CardDef :=
  { fusedAttack ELE_098_Y_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Entwine Ice, blue. -/
def ELE_099_B : CardDef :=
  { fusedAttack ELE_099_B_meta .ice (.grantKeyword .dominate) with status := .full }

/-- Entwine Lightning, red. -/
def ELE_100_R : CardDef :=
  { fusedAttack ELE_100_R_meta .lightning (.grantKeyword .goAgain) with status := .full }

/-- Entwine Lightning, yellow. -/
def ELE_101_Y : CardDef :=
  { fusedAttack ELE_101_Y_meta .lightning (.grantKeyword .goAgain) with status := .full }

/-- Entwine Lightning, blue. -/
def ELE_102_B : CardDef :=
  { fusedAttack ELE_102_B_meta .lightning (.grantKeyword .goAgain) with status := .full }

/-- A fused defense reaction makes the attacking hero pay resources or discard. -/
def bitingGale (base : CardDef) : CardDef :=
  let discard := Effect.prim (.discardChoice .attackingHero .any (.const 1))
  singleTalentFusion base .ice [] (.ifThen .additionalCostPaid
    (.unlessPayResources .attackingHero 2 discard) .nop)

/-- A fused attack creates Frostbite for the hero it hits. -/
def snowUnder (base : CardDef) : CardDef :=
  singleTalentFusion base .ice [.triggered .onHitHero false none (some .additionalCostPaid) {
    body := .prim (.createToken .defendingHero ELE_111.id 1) }]

/-- This Lightning Fusion can target a hero with an arcane attack trigger. -/
def shockwaveFusion (base : CardDef) (goAgainFromArcane : Bool) : CardDef :=
  let shock := Ability.triggered .onAttack false none (some .additionalCostPaid) {
    targets := [{ kind := .hero }],
    body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) }
  let goAgain := Ability.static_ (some (.dealtArcaneDamageThisTurn false)) .self_ (.grantKeyword .goAgain)
  singleTalentFusion base .lightning (shock :: if goAgainFromArcane then [goAgain] else [])

/-- A fused attack prepares the next non-attack action to be played at instant speed. -/
def velaFlash (base : CardDef) : CardDef :=
  let action : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let prepare := Effect.grant (.player .controller) (.nextCardAsInstant action) .thisTurn
  singleTalentFusion base .lightning [] (.ifThen .additionalCostPaid prepare .nop)

/-- Fusion and earlier arcane damage supply independent power modifiers. -/
def stirWildwood (base : CardDef) : CardDef :=
  let twoPower := ContinuousMod.addPower (.const 2)
  singleTalentFusion base .earth [
    .static_ (some .additionalCostPaid) .self_ twoPower,
    .static_ (some (.dealtArcaneDamageThisTurn true)) .self_ twoPower ]

/-- A successfully fused action deals its printed arcane damage to the declared hero. -/
def inspireLightning (base : CardDef) (damage : Nat) : CardDef :=
  let deal := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const damage))
  singleTalentFusion base .lightning [] (.ifThen .additionalCostPaid deal .nop) [{ kind := .hero }]

/-- Biting Gale, red. -/
def ELE_007_R : CardDef :=
  { bitingGale ELE_007_R_meta with status := .full }

/-- Biting Gale, yellow. -/
def ELE_008_Y : CardDef :=
  { bitingGale ELE_008_Y_meta with status := .full }

/-- Biting Gale, blue. -/
def ELE_009_B : CardDef :=
  { bitingGale ELE_009_B_meta with status := .full }

/-- Snow Under, red. -/
def ELE_022_R : CardDef :=
  { snowUnder ELE_022_R_meta with status := .full }

/-- Snow Under, yellow. -/
def ELE_023_Y : CardDef :=
  { snowUnder ELE_023_Y_meta with status := .full }

/-- Snow Under, blue. -/
def ELE_024_B : CardDef :=
  { snowUnder ELE_024_B_meta with status := .full }

/-- Rites of Lightning, red. -/
def ELE_070_R : CardDef :=
  { shockwaveFusion ELE_070_R_meta true with status := .full }

/-- Rites of Lightning, yellow. -/
def ELE_071_Y : CardDef :=
  { shockwaveFusion ELE_071_Y_meta true with status := .full }

/-- Rites of Lightning, blue. -/
def ELE_072_B : CardDef :=
  { shockwaveFusion ELE_072_B_meta true with status := .full }

/-- Arcanic Shockwave, red. -/
def ELE_073_R : CardDef :=
  { shockwaveFusion ELE_073_R_meta false with status := .full }

/-- Arcanic Shockwave, yellow. -/
def ELE_074_Y : CardDef :=
  { shockwaveFusion ELE_074_Y_meta false with status := .full }

/-- Arcanic Shockwave, blue. -/
def ELE_075_B : CardDef :=
  { shockwaveFusion ELE_075_B_meta false with status := .full }

/-- Vela Flash, red. -/
def ELE_076_R : CardDef :=
  { velaFlash ELE_076_R_meta with status := .full }

/-- Vela Flash, yellow. -/
def ELE_077_Y : CardDef :=
  { velaFlash ELE_077_Y_meta with status := .full }

/-- Vela Flash, blue. -/
def ELE_078_B : CardDef :=
  { velaFlash ELE_078_B_meta with status := .full }

/-- Stir the Wildwood, red. -/
def ELE_082_R : CardDef :=
  { stirWildwood ELE_082_R_meta with status := .full }

/-- Stir the Wildwood, yellow. -/
def ELE_083_Y : CardDef :=
  { stirWildwood ELE_083_Y_meta with status := .full }

/-- Stir the Wildwood, blue. -/
def ELE_084_B : CardDef :=
  { stirWildwood ELE_084_B_meta with status := .full }

/-- Inspire Lightning, red. -/
def ELE_088_R : CardDef :=
  { inspireLightning ELE_088_R_meta 3 with status := .full }

/-- Inspire Lightning, yellow. -/
def ELE_089_Y : CardDef :=
  { inspireLightning ELE_089_Y_meta 2 with status := .full }

/-- Inspire Lightning, blue. -/
def ELE_090_B : CardDef :=
  { inspireLightning ELE_090_B_meta 1 with status := .full }

/-- Briar's errata limits Earth to the first qualifying damage event each turn. -/
def briarEmbodiments (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered (.onControlledCardDamagesOpponent .attackAction) true none none {
      body := .prim (.createToken .controller ELE_109.id 1) },
    .triggered (.onPlayNthNonAttackAction 2) false none none {
      body := .prim (.createToken .controller ELE_110.id 1) }]

/-- Briar, Warden of Thorns (adult). -/
def ELE_062 : CardDef := { briarEmbodiments ELE_062_meta with status := .full }

/-- Briar (young). -/
def ELE_063 : CardDef := { briarEmbodiments ELE_063_meta with status := .full }

/-- A played Aura reacts to its saved Fusion payment and prepares the next action phase. -/
def fusedAuraPrep (base : CardDef) (talent : Talent) (power : Nat) (create : EffectDef) : CardDef :=
  singleTalentFusion base talent [
    .triggered .onEnterArena false none (some .additionalCostPaid) create,
    .triggered .onStartOfActionPhase false none none { body := .seqL [
      .prim (.destroy .self_),
      .grant (.nextCardPlayed .attackAction) (.addPower (.const power)) .thisTurn ] } ]

/-- Emerging Avalanche's entry can create a Frostbite for a declared hero. -/
def emergingAvalanche (base : CardDef) (power : Nat) : CardDef :=
  fusedAuraPrep base .ice power {
    targets := [{ kind := .hero }],
    body := .prim (.createToken (.ownerOfSlot 0) ELE_111.id 1) }

/-- Strength of Sequoia's entry can create a Seismic Surge for the controller. -/
def strengthOfSequoia (base : CardDef) (power : Nat) : CardDef :=
  fusedAuraPrep base .earth power {
    body := .prim (.createToken .controller WTR.WTR_075.id 1) }

/-- Emerging Avalanche, red. -/
def ELE_025_R : CardDef := { emergingAvalanche ELE_025_R_meta 3 with status := .full }

/-- Emerging Avalanche, yellow. -/
def ELE_026_Y : CardDef := { emergingAvalanche ELE_026_Y_meta 2 with status := .full }

/-- Emerging Avalanche, blue. -/
def ELE_027_B : CardDef := { emergingAvalanche ELE_027_B_meta 1 with status := .full }

/-- Strength of Sequoia, red. -/
def ELE_028_R : CardDef := { strengthOfSequoia ELE_028_R_meta 3 with status := .full }

/-- Strength of Sequoia, yellow. -/
def ELE_029_Y : CardDef := { strengthOfSequoia ELE_029_Y_meta 2 with status := .full }

/-- Strength of Sequoia, blue. -/
def ELE_030_B : CardDef := { strengthOfSequoia ELE_030_B_meta 1 with status := .full }

/-- A fused hero hit weakens the defender's first attack on their next turn. -/
def entangle (base : CardDef) : CardDef :=
  singleTalentFusion base .earth [
    .triggered .onHitHero false none (some .additionalCostPaid) {
      body := .grant (.firstAttackNextTurn .defendingHero) (.addPower (.const (-2))) .untilEndOfNextTurn }]

/-- Entangle, red. -/
def ELE_013_R : CardDef := { entangle ELE_013_R_meta with status := .full }

/-- Entangle, yellow. -/
def ELE_014_Y : CardDef := { entangle ELE_014_Y_meta with status := .full }

/-- Entangle, blue. -/
def ELE_015_B : CardDef := { entangle ELE_015_B_meta with status := .full }

/-- After a fused hero hit, choose an arsenal card to put on the bottom of its owner's deck. -/
def mulch (base : CardDef) : CardDef :=
  singleTalentFusion base .earth [
    .triggered .onHitHero false none (some .additionalCostPaid) {
      body := .prim (.putArsenalOnDeckBottom .defendingHero) }]

/-- Mulch, red. -/
def ELE_019_R : CardDef := { mulch ELE_019_R_meta with status := .full }

/-- Mulch, yellow. -/
def ELE_020_Y : CardDef := { mulch ELE_020_Y_meta with status := .full }

/-- Mulch, blue. -/
def ELE_021_B : CardDef := { mulch ELE_021_B_meta with status := .full }

/-- Earlier arcane damage and Earth Fusion authorize independent graveyard choices. -/
def ritesOfReplenishment (base : CardDef) : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  singleTalentFusion base .earth [
    .triggered .onAttack false none (some (.dealtArcaneDamageThisTurn false)) {
      body := .prim (.putGraveyardCardOnDeck .controller nonAttack true) },
    .triggered .onAttack false none (some .additionalCostPaid) {
      body := .prim (.putGraveyardCardOnDeck .controller .attackAction true) }]

/-- Rites of Replenishment, red. -/
def ELE_079_R : CardDef := { ritesOfReplenishment ELE_079_R_meta with status := .full }

/-- Rites of Replenishment, yellow. -/
def ELE_080_Y : CardDef := { ritesOfReplenishment ELE_080_Y_meta with status := .full }

/-- Rites of Replenishment, blue. -/
def ELE_081_B : CardDef := { ritesOfReplenishment ELE_081_B_meta with status := .full }

/-- Grant the two independent attack benefits paid for by this play's Fusion. -/
def ELE_091_Y : CardDef :=
  let scope := ModScope.allMatching .controller .attackAction
  { WTR.draftCard ELE_091_Y_meta [] (some {
    extraCosts := [{ cost := .fusion { talents := [.earth, .lightning], requiresAll := false }, optional := true }]
    body := .seqL [
      .ifThen (.fusedWith .earth) (.grant scope (.addPower (.const 3)) .thisTurn) .nop,
      .ifThen (.fusedWith .lightning) (.grant scope (.grantKeyword .goAgain) .thisTurn) .nop ] })
    with status := .full }

/-- Prepare a power bonus that waits for the next attack paid with a Fusion reveal. -/
def invigorate (base : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard base [] (some {
    body := .grant (.nextAttackWithCost .fusion) (.addPower (.const amount)) .thisTurn })

/-- Prepare the matching attack card, with the extra benefit checked at actual payment. -/
def weaveFusion (base : CardDef) (talent : Talent) (amount : Int) (extra : ContinuousMod) : CardDef :=
  let filter := { CardFilter.attackAction with anySupertypes := [.talent talent, .talent .elemental] }
  let target := ModScope.nextCardPlayed filter
  WTR.draftCard base [] (some { body := .seqL [
    .grant target (.addPower (.const amount)) .thisTurn,
    .grant target extra .thisTurn ] })


/-- Invigorate, red. -/
def ELE_103_R : CardDef :=
  { invigorate ELE_103_R_meta 4 with status := .full }

/-- Invigorate, yellow. -/
def ELE_104_Y : CardDef :=
  { invigorate ELE_104_Y_meta 3 with status := .full }

/-- Invigorate, blue. -/
def ELE_105_B : CardDef :=
  { invigorate ELE_105_B_meta 2 with status := .full }

/-- Weave Earth, red. -/
def ELE_122_R : CardDef :=
  { weaveFusion ELE_122_R_meta .earth 3 (.conditionalPower .fusedForPlay 1) with status := .full }

/-- Weave Earth, yellow. -/
def ELE_123_Y : CardDef :=
  { weaveFusion ELE_123_Y_meta .earth 2 (.conditionalPower .fusedForPlay 1) with status := .full }

/-- Weave Earth, blue. -/
def ELE_124_B : CardDef :=
  { weaveFusion ELE_124_B_meta .earth 1 (.conditionalPower .fusedForPlay 1) with status := .full }

/-- Weave Ice, red. -/
def ELE_154_R : CardDef :=
  { weaveFusion ELE_154_R_meta .ice 3 (.conditionalKeyword .fusedForPlay .dominate) with status := .full }

/-- Weave Ice, yellow. -/
def ELE_155_Y : CardDef :=
  { weaveFusion ELE_155_Y_meta .ice 2 (.conditionalKeyword .fusedForPlay .dominate) with status := .full }

/-- Weave Ice, blue. -/
def ELE_156_B : CardDef :=
  { weaveFusion ELE_156_B_meta .ice 1 (.conditionalKeyword .fusedForPlay .dominate) with status := .full }

/-- Weave Lightning, red. -/
def ELE_180_R : CardDef :=
  { weaveFusion ELE_180_R_meta .lightning 3 (.conditionalKeyword .fusedForPlay .goAgain) with status := .full }

/-- Weave Lightning, yellow. -/
def ELE_181_Y : CardDef :=
  { weaveFusion ELE_181_Y_meta .lightning 2 (.conditionalKeyword .fusedForPlay .goAgain) with status := .full }

/-- Weave Lightning, blue. -/
def ELE_182_B : CardDef :=
  { weaveFusion ELE_182_B_meta .lightning 1 (.conditionalKeyword .fusedForPlay .goAgain) with status := .full }

/-- Each selected Fusion talent adds its corresponding ability to later attacks this turn. -/
def ELE_092_R : CardDef :=
  let frost := Effect.unlessPayResources .defendingHero 2
    (.grant .self_ (.grantKeyword .dominate) .thisChainLink)
  let shock := Effect.prim (.dealDamage .generic .defendingHero (.const 3))
  let scope := ModScope.allAttacks .any
  { WTR.draftCard ELE_092_R_meta [] (some {
    extraCosts := [{ cost := .fusion { talents := [.ice, .lightning], requiresAll := false }, optional := true }]
    body := .seqL [
      .ifThen (.fusedWith .ice) (.grant scope (.grantTrigger .onAttack none frost) .thisTurn) .nop,
      .ifThen (.fusedWith .lightning) (.grant scope (.grantTrigger .onHitHero none shock) .thisTurn) .nop ] })
    with status := .full }

/-- Earth Fusion lowers the declared equipment's defense. Ice Fusion threatens an equipment
with zero defense controlled by the independently declared hero. -/
def ELE_093_B : CardDef :=
  let hero := PlayerRef.ownerOfSlot 1
  let equipment : CardFilter := { types := [.equipment], exactDefense := some 0 }
  let destroy := Effect.destroyPermanentChoice .controller equipment false .nop .nop (some hero)
  { WTR.draftCard ELE_093_B_meta [] (some {
    targets := [{ kind := .anyEquipment }, { kind := .hero }]
    extraCosts := [{ cost := .fusion { talents := [.earth, .ice], requiresAll := false }, optional := true }]
    body := .seqL [
      .ifThen (.fusedWith .earth) (.prim (.addCounter (.slot 0) .minusOneDefense (.const 1))) .nop,
      .ifThen (.fusedWith .ice) (.ifThen (.heroInGame hero) (.unlessPayResources hero 2 destroy) .nop) .nop ] })
    with status := .full }

/-- Oaken Old gains its attack bonuses only after satisfying both Fusion talents. -/
def ELE_005_R : CardDef :=
  { WTR.draftCard ELE_005_R_meta [
    .static_ (some .additionalCostPaid) .self_ (.addPower (.const 2)),
    .static_ (some .additionalCostPaid) .self_ (.grantKeyword .dominate),
    .triggered .onHitHero false none (some .additionalCostPaid) {
      body := .prim (.putRandomHandCardsOnBottom .defendingHero 2) }]
    (some {
      extraCosts := [{ cost := .fusion { talents := [.earth, .ice], requiresAll := true }, optional := true }]
      body := .nop }) with status := .full }

/-- Frost Lock taxes opposing payments and can prohibit zero-base-cost cards after a hit. -/
def ELE_035_B : CardDef :=
  let lock := Effect.grant (.player .defendingHero) (.cantPitchOrPlayBaseCost 0) .untilEndOfNextTurn
  { singleTalentFusion ELE_035_B_meta .ice [
      .triggered .onAttack false none none { body := .prim (.taxOpposingPaymentsThisTurn 1) },
      .triggered .onAttack false none (some (.fusedWith .ice)) { body := .seqL [
        .grant .self_ (.addPower (.const 1)) .thisChainLink,
        .grant .self_ (.grantTrigger .onHitHero none lock) .thisChainLink ] } ]
    with status := .full }

/-- Light it Up deals one fused damage event and suppresses the damaged hero's equipment activations. -/
def ELE_036_Y : CardDef :=
  let damage := Effect.prim (.dealDamage .generic .defendingHero (.controlledEquipment .defendingHero))
  let disabled := Effect.grant (.player .defendingHero) .disableEquipmentActivations .untilEndOfNextTurn
  { singleTalentFusion ELE_036_Y_meta .lightning [
      .triggered .onHitHero false none (some (.fusedWith .lightning)) { body := damage },
      .triggered .onDealDamageAtLeastEquipment false none none { body := disabled } ]
    with status := .full }

/-- A fused arrow makes cards and activated abilities cost every opponent another resource. -/
def coldWave (base : CardDef) : CardDef :=
  singleTalentFusion base .ice [
    .triggered .onAttack false none (some .additionalCostPaid) {
      body := .prim (.taxOpposingPaymentsThisTurn 1) }]

/-- Cold Wave, red. -/
def ELE_038_R : CardDef := { coldWave ELE_038_R_meta with status := .full }

/-- Cold Wave, yellow. -/
def ELE_039_Y : CardDef := { coldWave ELE_039_Y_meta with status := .full }

/-- Cold Wave, blue. -/
def ELE_040_B : CardDef := { coldWave ELE_040_B_meta with status := .full }

/-- Rampart of the Ram's Head offers a resource for one defense through the turn. -/
def ELE_203 : CardDef :=
  { WTR.draftCard ELE_203_meta [.triggered .onDefend false none none {
    body := .mayPayResources .controller 1 (.grant .self_ (.addDefense (.const 1)) .thisTurn) }] with status := .full }

/-- Return the attack to the bottom of its owner's deck if played from arsenal. -/
def evergreen (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onChainClose false none none {
    body := .ifThen .playedFromArsenal (.prim (.moveCard .self_ .deck .bottom true)) .nop }]

/-- Evergreen, red. -/
def ELE_119_R : CardDef := { evergreen ELE_119_R_meta with status := .full }

/-- Evergreen, yellow. -/
def ELE_120_Y : CardDef := { evergreen ELE_120_Y_meta with status := .full }

/-- Evergreen, blue. -/
def ELE_121_B : CardDef := { evergreen ELE_121_B_meta with status := .full }

/-- Sow Tomorrow returns a targeted Earth or Elemental action and draws when played from arsenal. -/
def sowTomorrow (base : CardDef) (minimum : Nat) : CardDef :=
  let filter : CardFilter := {
    types := [.action], minCost := some minimum,
    anySupertypes := [.talent .earth, .talent .elemental] }
  WTR.draftCard base [] (some {
    targets := [{ kind := .cardInZone .controller .graveyard, filter }],
    body := .seqL [
      .prim (.moveCard (.slot 0) .deck .bottom true),
      .prim (.banish .self_ false),
      .ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop ] })

/-- Sow Tomorrow, red. -/
def ELE_140_R : CardDef := { sowTomorrow ELE_140_R_meta 0 with status := .full }

/-- Sow Tomorrow, yellow. -/
def ELE_141_Y : CardDef := { sowTomorrow ELE_141_Y_meta 1 with status := .full }

/-- Sow Tomorrow, blue. -/
def ELE_142_B : CardDef := { sowTomorrow ELE_142_B_meta 2 with status := .full }

/-- Each elemental amulet is destroyed as a cost after its corresponding Fusion this turn. -/
def fusionAmulet (base : CardDef) (talent : Talent) (effect : EffectDef) : CardDef :=
  WTR.draftCard base [
    .activated .instant false {} [{ cost := .destroySelf }] (some (.fusedThisTurn (some talent))) false effect ]

/-- Amulet of Earth boosts controlled attack action cards for the turn. -/
def ELE_143_B : CardDef :=
  let attacks := ModScope.allMatching .controller .attackAction
  { fusionAmulet ELE_143_B_meta .earth { body := .seqL [
      .grant attacks (.addPower (.const 1)) .thisTurn,
      .grant attacks (.addDefense (.const 1)) .thisTurn ] } with status := .full }

/-- Heart of Ice adds a resource to each opponent's card plays and activations this turn. -/
def ELE_144 : CardDef := { WTR.draftCard ELE_144_meta [
    .activated .action true { actionPoints := 1, resources := 1 } [] none true {
      body := .prim (.taxOpposingPaymentsThisTurn 1) } ] with status := .full }

/-- Coat of Frost is destroyed as a cost to create a Frostbite under the chosen hero's control. -/
def ELE_145 : CardDef := { WTR.draftCard ELE_145_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }] none true {
      targets := [{ kind := .hero }]
      body := .prim (.createToken (.ownerOfSlot 0) ELE_111.id 1) } ] with status := .full }

/-- Amulet of Ice makes its chosen hero pay resources or discard. -/
def ELE_172_B : CardDef :=
  { fusionAmulet ELE_172_B_meta .ice {
      targets := [{ kind := .hero }],
      body := .unlessPayResources (.ownerOfSlot 0) 2
        (.prim (.discardChoice (.ownerOfSlot 0) .any (.const 1))) } with status := .full }

/-- Amulet of Lightning grants Go Again to the chosen public action card. -/
def ELE_201_B : CardDef :=
  { fusionAmulet ELE_201_B_meta .lightning {
      targets := [{ kind := .actionCard }],
      body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisTurn } with status := .full }

/-- Offer the targeted hero a payment instead of discarding one of their cards. -/
def wintersBite (base : CardDef) (cost : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }],
    body := .unlessPayResources (.ownerOfSlot 0) cost
      (.prim (.discardChoice (.ownerOfSlot 0) .any (.const 1))) })

/-- Winter's Bite, red. -/
def ELE_169_R : CardDef := { wintersBite ELE_169_R_meta 3 with status := .full }

/-- Winter's Bite, yellow. -/
def ELE_170_Y : CardDef := { wintersBite ELE_170_Y_meta 2 with status := .full }

/-- Winter's Bite, blue. -/
def ELE_171_B : CardDef := { wintersBite ELE_171_B_meta 1 with status := .full }

/-- A qualifying hero hit gives the victim the printed number of Frostbites. -/
def lateFrostbite (watch : DelayedAttackHit) (number : Nat) : Effect :=
  .onAttackHitThisTurn watch (.prim (.createToken .defendingHero ELE_111.id number))

/-- Ice Quake strengthens the next attack and watches every hero hit for the rest of the turn. -/
def iceQuake (base : CardDef) (power : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack .any) (.addPower (.const power)) .thisTurn,
    lateFrostbite { hitsHero := true, controllerOnly := false, once := false } 1 ] })

/-- Chill to the Bone watches for the next Ice or Elemental attack that hits a hero. -/
def chillToTheBone (base : CardDef) (number : Nat) : CardDef :=
  let filter : CardFilter := { anySupertypes := [.talent .ice, .talent .elemental] }
  WTR.draftCard base [] (some {
    body := lateFrostbite { filter, hitsHero := true, controllerOnly := false } number })

/-- Ice Quake, red. -/
def ELE_151_R : CardDef := { iceQuake ELE_151_R_meta 3 with status := .full }

/-- Ice Quake, yellow. -/
def ELE_152_Y : CardDef := { iceQuake ELE_152_Y_meta 2 with status := .full }

/-- Ice Quake, blue. -/
def ELE_153_B : CardDef := { iceQuake ELE_153_B_meta 1 with status := .full }

/-- Chill to the Bone, red. -/
def ELE_163_R : CardDef := { chillToTheBone ELE_163_R_meta 3 with status := .full }

/-- Chill to the Bone, yellow. -/
def ELE_164_Y : CardDef := { chillToTheBone ELE_164_Y_meta 2 with status := .full }

/-- Chill to the Bone, blue. -/
def ELE_165_B : CardDef := { chillToTheBone ELE_165_B_meta 1 with status := .full }

/-- Polar Blast offers the declared opponent payment and independently rewards arsenal origin. -/
def polarBlast (base : CardDef) (resources : Nat) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .opposingHero }]
    body := .seqL [
      .unlessPayResources (.ownerOfSlot 0) resources
        (.grant (.nextAttack .any) (.grantKeyword .dominate) .thisTurn),
      .ifThen .playedFromArsenal (.prim (.draw .controller (.const 1))) .nop ] })

/-- Polar Blast, red. -/
def ELE_166_R : CardDef := { polarBlast ELE_166_R_meta 3 with status := .full }

/-- Polar Blast, yellow. -/
def ELE_167_Y : CardDef := { polarBlast ELE_167_Y_meta 2 with status := .full }

/-- Polar Blast, blue. -/
def ELE_168_B : CardDef := { polarBlast ELE_168_B_meta 1 with status := .full }

/-- Honing Hood returns every arsenal card, then requires one face-down placement if possible. -/
def ELE_214 : CardDef :=
  { WTR.draftCard ELE_214_meta [
      .activated .instant false {} [{ cost := .destroySelf }] none false {
        body := .seqL [
          .prim (.returnArsenalToHand .controller),
          .prim (.putRequiredHandArsenal .controller .any (faceDown := true)) ] } ] with status := .full }

/-- Rosetta Thorn attacks for one resource and checks both action types when its trigger resolves. -/
def ELE_222 : CardDef :=
  { WTR.draftCard ELE_222_meta [
      .activated .action true { resources := 1 } [] none false { body := .prim .weaponAttack },
      .triggered .onAttack false none none {
        targets := [{ kind := .hero }]
        body := .ifThen .attackAndNonAttackActionPlayedThisTurn
          (.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 2))) .nop } ] with status := .full }

/-- Duskblade accumulates power counters and loses them unless both action types were played. -/
def ELE_223 : CardDef :=
  let both := Condition.attackAndNonAttackActionPlayedThisTurn
  { WTR.draftCard ELE_223_meta [
      .activated .action true { resources := 1 } [] none false { body := .prim .weaponAttack },
      .triggered .onAttack false none none {
        body := .ifThen both (.prim (.addCounter .self_ .plusOnePower (.const 1))) .nop },
      .triggered .onStartOfEndPhase false none none {
        body := .ifThen both .nop (.prim (.removeAllCounters .self_ (some .plusOnePower))) } ] with status := .full }

/-- Sutcliffe's Suede Hides spend one resource after the controller played a non-attack action. -/
def ELE_225 : CardDef := { WTR.draftCard ELE_225_meta [
    .activated .attackReaction false { resources := 1 } [{ cost := .destroySelf }]
      (some .nonAttackActionPlayedThisTurn) false {
        targets := [{ kind := .attackAction }]
        body := .grant (.obj (.slot 0)) (.grantKeyword .goAgain) .thisChainLink } ]
  with status := .full }

/-- Sting of Sorcery grants an arcane trigger to controlled attack action cards while in the arena. -/
def ELE_226_B : CardDef :=
  let damage := Effect.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))
  { WTR.draftCard ELE_226_B_meta [
      .static_ none (.allMatching .controller .attackAction)
        (.grantTrigger .onAttack none damage [{ kind := .hero }]),
      .triggered .onStartOfEndPhase false none none { body := .prim (.destroy .self_) } ] with status := .full }

/-- Sigil charges the attacking hero and has extra defense once its controller has dealt arcane damage. -/
def sigilOfSuffering (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ (some (.dealtArcaneDamageThisTurn false)) .self_ (.addDefense (.const 1))]
    (some { body := .prim (.dealDamage .arcane .attackingHero (.const 1)) })

/-- Sigil of Suffering, red. -/
def ELE_227_R : CardDef := { sigilOfSuffering ELE_227_R_meta with status := .full }

/-- Sigil of Suffering, yellow. -/
def ELE_228_Y : CardDef := { sigilOfSuffering ELE_228_Y_meta with status := .full }

/-- Sigil of Suffering, blue. -/
def ELE_229_B : CardDef := { sigilOfSuffering ELE_229_B_meta with status := .full }

/-- Strengthen the exact attack action card whose printed cost permits Lightning Press. -/
def lightningPress (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [{ kind := .combatCard, filter := { CardFilter.attackAction with maxCost := some 1 } }]
    body := .grant (.obj (.slot 0)) (.addPower (.const amount)) .thisTurn })

/-- Strengthen an Earth or Elemental action card already defending an attack. -/
def summerwoodShelter (card : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard card [] (some {
    targets := [{ kind := .cardDefendingAttack .any, filter := {
      types := [.action], anySupertypes := [.talent .earth, .talent .elemental] } }]
    body := .grant (.obj (.slot 0)) (.addDefense (.const amount)) .thisTurn })

/-- Summerwood Shelter, red. -/
def ELE_125_R : CardDef := { summerwoodShelter ELE_125_R_meta 4 with status := .full }

/-- Summerwood Shelter, yellow. -/
def ELE_126_Y : CardDef := { summerwoodShelter ELE_126_Y_meta 3 with status := .full }

/-- Summerwood Shelter, blue. -/
def ELE_127_B : CardDef := { summerwoodShelter ELE_127_B_meta 2 with status := .full }

/-- Lightning Press, red. -/
def ELE_183_R : CardDef := { lightningPress ELE_183_R_meta 3 with status := .full }

/-- Lightning Press, yellow. -/
def ELE_184_Y : CardDef := { lightningPress ELE_184_Y_meta 2 with status := .full }

/-- Lightning Press, blue. -/
def ELE_185_B : CardDef := { lightningPress ELE_185_B_meta 1 with status := .full }

/-- These equipment abilities become available after their controller takes positive damage. -/
def preventAfterTakingDamage (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false {} [{ cost := .destroySelf }]
    (some .tookDamageThisTurn) false {
      body := .prim (.preventNextDamage .controller (.const 1) .thisTurn none) }]

/-- Runaways sacrifices itself to prevent the next point of damage after taking damage. -/
def ELE_236 : CardDef := { preventAfterTakingDamage ELE_236_meta with status := .full }

/-- Spellbound Creepers lets one non-attack action be played at instant timing. -/
def ELE_224 : CardDef :=
  let bind := CounterKind.named "bind"
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  { WTR.draftCard ELE_224_meta [
      .activated .instant true { resources := 1 } [{ cost := .addCounters bind 1 }]
        (some .attackedOrDefendedWithAttackActionThisTurn) false {
          body := .grant (.player .controller) (.nextCardAsInstant nonAttack) .thisTurn },
      .triggered .onStartOfEndPhase false none none {
        body := .ifThen (.dealtLessArcaneThanSourceCounters bind) (.prim (.destroy .self_)) .nop } ]
    with status := .full }

/-- New Horizon grants another arsenal zone and destroys the cards left when the equipment breaks. -/
def ELE_213 : CardDef :=
  { WTR.draftCard ELE_213_meta [
      .static_ none .self_ .extraArsenalWithFaceUpCard,
      .triggered .onDestroy false none none { body := .prim (.destroyArsenal .controller) } ]
    with status := .full }

/-- Singeing Steelblade, red, targets a hero with one arcane damage on attack. -/
def ELE_230_R : CardDef := { MON.arcaneOnAttack ELE_230_R_meta 1 with status := .full }

/-- Singeing Steelblade, yellow. -/
def ELE_231_Y : CardDef := { MON.arcaneOnAttack ELE_231_Y_meta 1 with status := .full }

/-- Singeing Steelblade, blue. -/
def ELE_232_B : CardDef := { MON.arcaneOnAttack ELE_232_B_meta 1 with status := .full }

/-- Aurora creates an Embodiment of Lightning after playing a Lightning card. -/
def auroraLightning (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .activated .instant true { resources := 2 } [] (some (.playedSupertypeThisTurn (.talent .lightning))) false {
      body := .prim (.createToken .controller ELE_110.id 1) }]

/-- Card definitions with behavior available in the simulation database. -/
def overrides : List CardDef :=
  [
  ELE_000, ELE_001, ELE_002, ELE_003, ELE_004_R, ELE_006_B, ELE_031, ELE_032, ELE_033, ELE_034, ELE_035_B, ELE_036_Y, ELE_037_R,
  ELE_041_R, ELE_042_Y, ELE_043_B,
  ELE_044_R, ELE_045_Y, ELE_046_B, ELE_047_R, ELE_048_Y, ELE_049_B, ELE_050_R, ELE_051_Y, ELE_052_B,
  ELE_059_R, ELE_060_Y, ELE_061_B, ELE_062, ELE_063, ELE_064_R, ELE_065_Y, ELE_066_B,
  ELE_186_R, ELE_187_Y, ELE_188_B,
  ELE_113_Y, ELE_114_B, ELE_115, ELE_116, ELE_117_R, ELE_118_B, ELE_146_B, ELE_175_Y,
  ELE_147_B, ELE_173, ELE_174, ELE_198_R, ELE_199_Y, ELE_200_B,
  ELE_067_R, ELE_068_Y, ELE_069_B, ELE_085_R, ELE_086_Y, ELE_087_B, ELE_226_B,
  ELE_106_R, ELE_107_Y, ELE_108_B, ELE_143_B, ELE_172_B, ELE_201_B,
  ELE_209_R, ELE_210_Y, ELE_211_B, ELE_216_R, ELE_217_Y, ELE_218_B,
  ELE_112_R, ELE_213, ELE_224, ELE_227_R, ELE_228_Y, ELE_229_B,
  ELE_093_B,
  ELE_144, ELE_145, ELE_195_R, ELE_196_Y, ELE_197_B, ELE_230_R, ELE_231_Y, ELE_232_B,
  ELE_140_R, ELE_141_Y, ELE_142_B, ELE_206_R, ELE_207_Y, ELE_208_B, ELE_233, ELE_234, ELE_236,
  ELE_125_R, ELE_126_Y, ELE_127_B, ELE_183_R, ELE_184_Y, ELE_185_B,
  ELE_166_R, ELE_167_Y, ELE_168_B, ELE_214, ELE_222, ELE_223, ELE_225,
  ELE_151_R,ELE_152_Y,ELE_153_B,ELE_163_R,ELE_164_Y,ELE_165_B,
  ELE_203,
  ELE_119_R, ELE_120_Y, ELE_121_B,
  ELE_169_R, ELE_170_Y, ELE_171_B,
  ELE_103_R, ELE_104_Y, ELE_105_B, ELE_122_R, ELE_123_Y, ELE_124_B, ELE_154_R, ELE_155_Y, ELE_156_B, ELE_180_R, ELE_181_Y, ELE_182_B, ELE_005_R, ELE_038_R, ELE_039_Y, ELE_040_B, ELE_091_Y, ELE_092_R,
   ELE_013_R, ELE_014_Y, ELE_015_B, ELE_019_R, ELE_020_Y, ELE_021_B, ELE_079_R, ELE_080_Y, ELE_081_B,
  ELE_025_R, ELE_026_Y, ELE_027_B, ELE_028_R, ELE_029_Y, ELE_030_B,
  ELE_007_R, ELE_008_Y, ELE_009_B, ELE_022_R, ELE_023_Y, ELE_024_B,
  ELE_070_R, ELE_071_Y, ELE_072_B, ELE_073_R, ELE_074_Y, ELE_075_B,
  ELE_076_R, ELE_077_Y, ELE_078_B, ELE_082_R, ELE_083_Y, ELE_084_B,
  ELE_088_R, ELE_089_Y, ELE_090_B,
  ELE_010_R, ELE_011_Y, ELE_012_B, ELE_016_R, ELE_017_Y, ELE_018_B,
  ELE_053_R, ELE_054_Y, ELE_055_B, ELE_056_R, ELE_057_Y, ELE_058_B,
  ELE_094_R, ELE_095_Y, ELE_096_B, ELE_097_R, ELE_098_Y, ELE_099_B,
  ELE_100_R, ELE_101_Y, ELE_102_B,
  ELE_205_B, ELE_215_R, ELE_219_R, ELE_220_Y, ELE_221_B, ELE_131_R, ELE_132_Y, ELE_133_B,
   ELE_111, ELE_157_R, ELE_158_Y, ELE_159_B,
   ELE_148_R, ELE_149_Y, ELE_150_B,
   ELE_177_R, ELE_178_Y, ELE_179_B,
   ELE_176_B, ELE_202,
   ELE_134_R, ELE_135_Y, ELE_136_B,ELE_109, ELE_110, ELE_128_R, ELE_129_Y, ELE_130_B, ELE_137_R, ELE_138_Y, ELE_139_B,
   ELE_160_R, ELE_161_Y, ELE_162_B,
   ELE_189_R, ELE_190_Y, ELE_191_B, ELE_192_R, ELE_193_Y, ELE_194_B, ELE_204, ELE_235]

/-- Logical cards first printed in the Tales of Aria release. -/
def eleCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.ELE

end
