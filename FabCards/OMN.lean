module

public import FabCards.OMN.Meta
public import FabCards.DTD
public import FabCards.HNT
public import FabCards.UPR
public import FabCards.ARC
public import FabCards.DYN
public import FabCards.ELE
public import FabCards.HVY

@[expose] public section

namespace FabCards.OMN

open Fab FabCards.OMN.Meta

/-- Flash Bolt, red. -/
def OMN_106_R : CardDef := { ARC.arcaneAtHero OMN_106_R_meta 3 with status := .full }

/-- Flash Bolt, yellow. -/
def OMN_107_Y : CardDef := { ARC.arcaneAtHero OMN_107_Y_meta 2 with status := .full }

/-- Flash Bolt, blue. -/
def OMN_108_B : CardDef := { ARC.arcaneAtHero OMN_108_B_meta 1 with status := .full }

/-- Tome of Quandaries creates two Ponders. -/
def OMN_133_B : CardDef := { WTR.draftCard OMN_133_B_meta [] (some {
  body := .prim (.createToken .controller DYN.DYN_244.id 2) }) with status := .full }

/-- Cosmic Flare provides three resources. -/
def OMN_187_R : CardDef := { WTR.draftCard OMN_187_R_meta [] (some {
  body := .prim (.gainResource .controller (.const 3)) }) with status := .full }

/-- Starworld Warning creates two Lightning Flow tokens. -/
def OMN_188_Y : CardDef := { WTR.draftCard OMN_188_Y_meta [] (some {
  body := .prim (.createToken .controller OMN_203_meta.id 2) }) with status := .full }

/-- Starlight Road lets the controller choose the token to create. -/
def OMN_189_B : CardDef := { WTR.draftCard OMN_189_B_meta [] (some {
  body := .chooseOneL [.prim (.createToken .controller ELE.ELE_110.id 1),
    .prim (.createToken .controller OMN_203_meta.id 1)] }) with status := .full }

/-- Lightning Flow has no printed abilities. -/
def OMN_203 : CardDef := { OMN_203_meta with status := .full }

/-- Electrolyze, red. -/
def OMN_163_R : CardDef := { OMN_163_R_meta with status := .full }

/-- Electrolyze, yellow. -/
def OMN_164_Y : CardDef := { OMN_164_Y_meta with status := .full }

/-- Electrolyze, blue. -/
def OMN_165_B : CardDef := { OMN_165_B_meta with status := .full }

/-- Tap the hero and destroy this equipment to create a one-point shield. -/
def sanctuaryArmor (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false {} [{ cost := .tapHero }, { cost := .destroySelf }]
    none false { body := .prim (.preventDamageOnce .controller (.const 1)) }]

/-- Helm of Astral Sanctuary. -/
def OMN_209 : CardDef := { sanctuaryArmor OMN_209_meta with status := .full }

/-- Robe of Astral Sanctuary. -/
def OMN_210 : CardDef := { sanctuaryArmor OMN_210_meta with status := .full }

/-- Gloves of Astral Sanctuary. -/
def OMN_211 : CardDef := { sanctuaryArmor OMN_211_meta with status := .full }

/-- Boots of Astral Sanctuary. -/
def OMN_212 : CardDef := { sanctuaryArmor OMN_212_meta with status := .full }

/-- Lionclaw Maul gets extra power above base and makes the crowd boo when it hits a hero. -/
def OMN_247 : CardDef :=
  { WTR.draftCard OMN_247_meta [
      .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .tapSource }]
        none false { body := .prim .weaponAttack },
      .static_ none .self_ (.addPowerAboveBase 1),
      .triggered .onHitHero false none none { body := .prim (.crowdRespond (.player .controller) .boo) } ]
    with status := .full }

/-- Tap to attack and optionally wager Gold on Pile Driver's hit. -/
def OMN_230 : CardDef :=
  { WTR.draftCard OMN_230_meta [
      .activated .action false { actionPoints := 1, resources := 4 } [{ cost := .tapSource }]
        none false { body := .prim .weaponAttack },
      .triggered .onAttack false none none { body := HVY.optionalWager (.tokens [DYN.DYN_243.id]) }]
    with status := .full }

/-- Throw a Shuriken Item, paying its destruction cost for the current chain's Close Step. -/
def shurikenAttack (base : CardDef) (abilities : List Ability) : CardDef :=
  WTR.draftCard base (.activated .action false { resources := 1 }
    [{ cost := .tapSource }, { cost := .destroySelfOnCombatClose }]
    none true { body := .prim (.arenaAttack .shuriken) } :: abilities)

/-- Evasive Nageboshi cannot be defended by equipment or reactions. -/
def OMN_232_B : CardDef := { shurikenAttack OMN_232_B_meta [
  .static_ none .self_ (.forbidDefendingTypes [.equipment, .attackReaction, .defenseReaction]) ]
  with status := .full }

/-- Razor Ring weakens the first action card that its hit hero next defends with on this chain. -/
def OMN_233_B : CardDef :=
  let weaken := Effect.grant (.nextMatchingDefender .defendingHero { types := [.action] })
    (.addDefense (.const (-1))) .thisCombatChain
  { shurikenAttack OMN_233_B_meta [.triggered .onHitHero false none none { body := weaken }]
    with status := .full }

/-- Stun Star taps the hero it hits. -/
def OMN_234_B : CardDef := { shurikenAttack OMN_234_B_meta [
  .triggered .onHitHero false none none { body := .prim (.tapHeroOrPermanent .defendingHero { types := [.hero] }) } ]
  with status := .full }

/-- Stinging Sprite's attack and defense triggers each declare a hero target. -/
def stingingSprite (base : CardDef) : CardDef :=
  let effect : EffectDef :=
    { targets := [{ kind := .hero }]
      body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) }
  WTR.draftCard base [.triggered .onAttack false none none effect,
    .triggered .onDefend false none none effect]

/-- Stinging Sprite, red. -/
def OMN_056_R : CardDef := { stingingSprite OMN_056_R_meta with status := .full }

/-- Stinging Sprite, yellow. -/
def OMN_057_Y : CardDef := { stingingSprite OMN_057_Y_meta with status := .full }

/-- Stinging Sprite, blue. -/
def OMN_058_B : CardDef := { stingingSprite OMN_058_B_meta with status := .full }

/-- Give a Fragment card a native effect for its Fragment completion. -/
def onFragment (base : CardDef) (body : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onFragment false none none { body }]

/-- Unwinding Finality rewards hits and lets a fragment recover a Lightning instant. -/
def OMN_004_R : CardDef := { WTR.draftCard OMN_004_R_meta [
    .triggered .onHit false none none { body := .prim (.draw .controller (.const 1)) },
    .triggered .onFragment false none none {
      body := .prim (.putGraveyardCardOnDeck .controller {
        types := [.instant], supertypes := [.talent .lightning] }) }]
  with status := .full }

/-- Fraying Lifeforce, red. -/
def OMN_007_R : CardDef := { onFragment OMN_007_R_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Scattering Conflux, red. -/
def OMN_008_R : CardDef := { onFragment OMN_008_R_meta (.prim (.createToken .controller ELE.ELE_110.id 1)) with status := .full }

/-- Polarus Pulse Ray, red. -/
def OMN_009_R : CardDef := { onFragment OMN_009_R_meta (.prim (.dealDamage .arcane .defendingHero (.const 1))) with status := .full }

/-- Polarus Pulse Ray, yellow. -/
def OMN_010_Y : CardDef := { onFragment OMN_010_Y_meta (.prim (.dealDamage .arcane .defendingHero (.const 1))) with status := .full }

/-- Polarus Pulse Ray, blue. -/
def OMN_011_B : CardDef := { onFragment OMN_011_B_meta (.prim (.dealDamage .arcane .defendingHero (.const 1))) with status := .full }

/-- Ebbing Arcstride, red. -/
def OMN_018_R : CardDef := { onFragment OMN_018_R_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Ebbing Arcstride, yellow. -/
def OMN_019_Y : CardDef := { onFragment OMN_019_Y_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Ebbing Arcstride, blue. -/
def OMN_020_B : CardDef := { onFragment OMN_020_B_meta (.grant .self_ (.grantKeyword .goAgain) .thisChainLink) with status := .full }

/-- Pulsing Cardia, red. -/
def OMN_021_R : CardDef := { onFragment OMN_021_R_meta (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Pulsing Cardia, yellow. -/
def OMN_022_Y : CardDef := { onFragment OMN_022_Y_meta (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Pulsing Cardia, blue. -/
def OMN_023_B : CardDef := { onFragment OMN_023_B_meta (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- Shattering Flowtide, red. -/
def OMN_024_R : CardDef := { onFragment OMN_024_R_meta (.prim (.createToken .controller OMN_203.id 1)) with status := .full }

/-- Shattering Flowtide, yellow. -/
def OMN_025_Y : CardDef := { onFragment OMN_025_Y_meta (.prim (.createToken .controller OMN_203.id 1)) with status := .full }

/-- Shattering Flowtide, blue. -/
def OMN_026_B : CardDef := { onFragment OMN_026_B_meta (.prim (.createToken .controller OMN_203.id 1)) with status := .full }

/-- Erode Authority, red. -/
def OMN_044_R : CardDef := { OMN_044_R_meta with status := .full }

/-- Erode Authority, yellow. -/
def OMN_045_Y : CardDef := { OMN_045_Y_meta with status := .full }

/-- Erode Authority, blue. -/
def OMN_046_B : CardDef := { OMN_046_B_meta with status := .full }

/-- Create the specified token when this aura leaves the arena. -/
def wardDeparture (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onLeaveArena false none none {
    body := .prim (.createToken .controller token 1) }]

/-- Circular Flowtide leaves a Lightning Flow. -/
def OMN_033_Y : CardDef := { wardDeparture OMN_033_Y_meta OMN_203.id with status := .full }

/-- Nebulus Cycle leaves a Ponder. -/
def OMN_035_Y : CardDef := { wardDeparture OMN_035_Y_meta DYN.DYN_244.id with status := .full }

/-- Opt once when Conflicting Thoughts attacks. -/
def conflictingThoughts (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onAttack false none none { body := .prim (.opt .controller 1) }]

/-- Conflicting Thoughts, red. -/
def OMN_219_R : CardDef := { conflictingThoughts OMN_219_R_meta with status := .full }

/-- Conflicting Thoughts, yellow. -/
def OMN_220_Y : CardDef := { conflictingThoughts OMN_220_Y_meta with status := .full }

/-- Conflicting Thoughts, blue. -/
def OMN_221_B : CardDef := { conflictingThoughts OMN_221_B_meta with status := .full }

/-- The three Duality families can discard themselves to damage a hero and make a Lightning Flow. -/
def duality (base : CardDef) : CardDef :=
  let ability := Ability.discardFromHand {
    targets := [{ kind := .hero }]
    body := .seqL [.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)),
      .prim (.createToken .controller OMN_203.id 1)] } 1
  { base with front := { base.front with abilities := base.front.abilities ++ [ability] } }

/-- Cosmic Duality, red. -/
def OMN_015_R : CardDef :=
  { duality OMN_015_R_meta with status := .full }

/-- Cosmic Duality, yellow. -/
def OMN_016_Y : CardDef :=
  { duality OMN_016_Y_meta with status := .full }

/-- Cosmic Duality, blue. -/
def OMN_017_B : CardDef :=
  { duality OMN_017_B_meta with status := .full }

/-- Voltbound Duality, red. -/
def OMN_077_R : CardDef :=
  { duality OMN_077_R_meta with status := .full }

/-- Voltbound Duality, yellow. -/
def OMN_078_Y : CardDef :=
  { duality OMN_078_Y_meta with status := .full }

/-- Voltbound Duality, blue. -/
def OMN_079_B : CardDef :=
  { duality OMN_079_B_meta with status := .full }

/-- Nebula Duality, red. -/
def OMN_121_R : CardDef :=
  { duality (UPR.arcaneToLiving OMN_121_R_meta 3) with status := .full }

/-- Nebula Duality, yellow. -/
def OMN_122_Y : CardDef :=
  { duality (UPR.arcaneToLiving OMN_122_Y_meta 2) with status := .full }

/-- Nebula Duality, blue. -/
def OMN_123_B : CardDef :=
  { duality (UPR.arcaneToLiving OMN_123_B_meta 1) with status := .full }

/-- Make a Lightning Flow and strengthen the next Runeblade or Lightning attack. -/
def joltstep (base : CardDef) (bonus : Nat) : CardDef :=
  let matching : CardFilter := { anySupertypes := [.class_ .runeblade, .talent .lightning] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextAttack matching) (.addPower (.const bonus)) .thisTurn,
    .prim (.createToken .controller OMN_203.id 1)] })

/-- Electryn Joltstep, red. -/
def OMN_080_R : CardDef :=
  { joltstep OMN_080_R_meta 3 with status := .full }

/-- Electryn Joltstep, yellow. -/
def OMN_081_Y : CardDef :=
  { joltstep OMN_081_Y_meta 2 with status := .full }

/-- Electryn Joltstep, blue. -/
def OMN_082_B : CardDef :=
  { joltstep OMN_082_B_meta 1 with status := .full }

/-- Constella Waves taps its controller's hero and sacrifices itself to Amp once. -/
def OMN_097 : CardDef :=
  { WTR.draftCard OMN_097_meta [.activated .instant false {} [{ cost := .tapHero }, { cost := .destroySelf }]
    none false { body := .prim (.amp .controller 1) }] with status := .full }

/-- Match a face-up Lightning Flow that the effect's chooser controls. -/
def lightningFlowFilter : CardFilter := { nameIn := ["Lightning Flow"] }

/-- Mercurial Skies equips the next eligible card with Go Again and a once-per-card damage trigger. -/
def mercurialSkies (base : CardDef) (amount : Int) : CardDef :=
  let matching := { CardFilter.attackAction with anySupertypes := [.class_ .runeblade, .talent .lightning] }
  let reward := Effect.prim (.dealDamage .arcane .defendingHero (.const amount))
  let flow := { lightningFlowFilter with types := [.token] }
  let onDamage := Effect.destroyPermanentChoice .controller flow true reward .nop
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextCardPlayed matching) (.grantKeyword .goAgain) .thisTurn,
    .grant (.nextCardPlayed matching) (.grantTrigger .onFirstDamageToHero none onDamage []) .thisTurn ] })

/-- Mercurial Skies, red. -/
def OMN_059_R : CardDef := { mercurialSkies OMN_059_R_meta 3 with status := .full }

/-- Mercurial Skies, yellow. -/
def OMN_060_Y : CardDef := { mercurialSkies OMN_060_Y_meta 2 with status := .full }

/-- Mercurial Skies, blue. -/
def OMN_061_B : CardDef := { mercurialSkies OMN_061_B_meta 1 with status := .full }

/-- Amplify the next arcane damage event and spend a Lightning Flow to gain Go Again. -/
def arcRamp (base : CardDef) (amount : Nat) : CardDef :=
  let reward := Effect.grant .self_ (.grantKeyword .goAgain) .thisTurn
  WTR.draftCard base [] (some { body := .seqL [
    .prim (.amp .controller amount),
    .destroyPermanentChoice .controller lightningFlowFilter true reward .nop ] })

/-- An attacking card can spend a Lightning Flow for its printed modifier. -/
def lightningFlowAttack (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  let reward := Effect.grant .self_ modifier .thisChainLink
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .destroyPermanentChoice .controller lightningFlowFilter true reward .nop }]

/-- Arc Ramp, amount 3. -/
def OMN_100_R : CardDef := { arcRamp OMN_100_R_meta 3 with status := .full }

/-- Arc Ramp, amount 2. -/
def OMN_101_Y : CardDef := { arcRamp OMN_101_Y_meta 2 with status := .full }

/-- Arc Ramp, amount 1. -/
def OMN_102_B : CardDef := { arcRamp OMN_102_B_meta 1 with status := .full }

/-- Astral Assault, red. -/
def OMN_160_R : CardDef := { lightningFlowAttack OMN_160_R_meta (.addPower (.const 2)) with status := .full }

/-- Astral Assault, yellow. -/
def OMN_161_Y : CardDef := { lightningFlowAttack OMN_161_Y_meta (.addPower (.const 2)) with status := .full }

/-- Astral Assault, blue. -/
def OMN_162_B : CardDef := { lightningFlowAttack OMN_162_B_meta (.addPower (.const 2)) with status := .full }

/-- Stellar Glide, red. -/
def OMN_175_R : CardDef := { lightningFlowAttack OMN_175_R_meta (.grantKeyword .goAgain) with status := .full }

/-- Stellar Glide, yellow. -/
def OMN_176_Y : CardDef := { lightningFlowAttack OMN_176_Y_meta (.grantKeyword .goAgain) with status := .full }

/-- Stellar Glide, blue. -/
def OMN_177_B : CardDef := { lightningFlowAttack OMN_177_B_meta (.grantKeyword .goAgain) with status := .full }


/-- Strengthen this attack after an instant and make a Lightning Flow if it hits. -/
def instantPoweredFlowAttack (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [
    .static_ (some (.playedInstantCardOnLink false)) .self_ (.addPower (.const power)),
    .triggered .onHit false none none { body := .prim (.createToken .controller OMN_203.id 1) }]

/-- Flittering Spike, red. -/
def OMN_166_R : CardDef :=
  { instantPoweredFlowAttack OMN_166_R_meta 2 with status := .full }

/-- Flittering Spike, yellow. -/
def OMN_167_Y : CardDef :=
  { instantPoweredFlowAttack OMN_167_Y_meta 2 with status := .full }

/-- Flittering Spike, blue. -/
def OMN_168_B : CardDef :=
  { instantPoweredFlowAttack OMN_168_B_meta 2 with status := .full }

/-- Volatile Fluxor, red. -/
def OMN_178_R : CardDef :=
  { instantPoweredFlowAttack OMN_178_R_meta 3 with status := .full }

/-- Volatile Fluxor, yellow. -/
def OMN_179_Y : CardDef :=
  { instantPoweredFlowAttack OMN_179_Y_meta 2 with status := .full }

/-- Volatile Fluxor, blue. -/
def OMN_180_B : CardDef :=
  { instantPoweredFlowAttack OMN_180_B_meta 1 with status := .full }

/-- Flittering Forcefield, red. -/
def OMN_181_R : CardDef :=
  { WTR.draftCard OMN_181_R_meta [.static_ (some (.playedInstantCardOnLink true)) .self_ (.addDefense (.const 1))] with status := .full }

/-- Flittering Forcefield, yellow. -/
def OMN_182_Y : CardDef :=
  { WTR.draftCard OMN_182_Y_meta [.static_ (some (.playedInstantCardOnLink true)) .self_ (.addDefense (.const 1))] with status := .full }

/-- Flittering Forcefield, blue. -/
def OMN_183_B : CardDef :=
  { WTR.draftCard OMN_183_B_meta [.static_ (some (.playedInstantCardOnLink true)) .self_ (.addDefense (.const 1))] with status := .full }

/-- Change an any-living-target bolt's damage after an instant has entered your graveyard. -/
def starfallBolt (base : CardDef) (normal starfall : Int) : CardDef :=
  let bolt (amount : Int) := Effect.prim (.dealDamageToLiving .arcane (.slot 0) (.const amount))
  WTR.draftCard base [] (some {
    targets := [{ kind := .livingCard }]
    body := .ifThen .instantEnteredGraveyardThisTurn (bolt starfall) (bolt normal) })

/-- Comet Collision, red. -/
def OMN_109_R : CardDef :=
  { starfallBolt OMN_109_R_meta 3 4 with status := .full }

/-- Comet Collision, yellow. -/
def OMN_110_Y : CardDef :=
  { starfallBolt OMN_110_Y_meta 2 3 with status := .full }

/-- Comet Collision, blue. -/
def OMN_111_B : CardDef :=
  { starfallBolt OMN_111_B_meta 1 2 with status := .full }

/-- Meteoric Impact, red. -/
def OMN_118_R : CardDef :=
  { starfallBolt OMN_118_R_meta 3 5 with status := .full }

/-- Meteoric Impact, yellow. -/
def OMN_119_Y : CardDef :=
  { starfallBolt OMN_119_Y_meta 2 4 with status := .full }

/-- Meteoric Impact, blue. -/
def OMN_120_B : CardDef :=
  { starfallBolt OMN_120_B_meta 1 3 with status := .full }

/-- Haven Veil protects only against arcane damage during the turn it enters. -/
def havenVeil (base : CardDef) (prevented : Nat) : CardDef :=
  WTR.draftCard base [
    .triggered .onEnterArena false none none {
      body := .prim (.preventNextDamage .controller (.const prevented) .thisTurn (some .arcane)) },
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]

/-- Haven Veil, red. -/
def OMN_137_R : CardDef := { havenVeil OMN_137_R_meta 3 with status := .full }

/-- Haven Veil, yellow. -/
def OMN_138_Y : CardDef := { havenVeil OMN_138_Y_meta 2 with status := .full }

/-- Haven Veil, blue. -/
def OMN_139_B : CardDef := { havenVeil OMN_139_B_meta 1 with status := .full }

/-- The matching paid play gets a discount and increases its first damage event by one. -/
def chromaticRefinement (base : CardDef) (color : ColorStrip) : CardDef :=
  let matching : CardFilter := { color := some color }
  WTR.draftCard base [.triggered .onStartOfActionPhase false none none { body := .seqL [
    .prim (.destroy .self_),
    .grant (.nextCardCosts matching 1) (.modifyCost (-1)) .thisTurn,
    .grant (.player .controller) (.addToFirstDamageOfNextCard matching 1) .thisTurn ] }]

/-- Chromatic Refinement, red. -/
def OMN_193_R : CardDef := { chromaticRefinement OMN_193_R_meta .red with status := .full }

/-- Chromatic Refinement, yellow. -/
def OMN_194_Y : CardDef := { chromaticRefinement OMN_194_Y_meta .yellow with status := .full }

/-- Chromatic Refinement, blue. -/
def OMN_195_B : CardDef := { chromaticRefinement OMN_195_B_meta .blue with status := .full }

/-- Exchange the aura for Go Again on the next attack when its controller's action phase starts. -/
def thunderousRetort (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfActionPhase false none none { body := .seqL [
    .prim (.destroy .self_), .grant (.nextAttack .any) (.grantKeyword .goAgain) .thisTurn ] }]

/-- Thunderous Retort, red. -/
def OMN_196_R : CardDef := { thunderousRetort OMN_196_R_meta with status := .full }

/-- Thunderous Retort, yellow. -/
def OMN_197_Y : CardDef := { thunderousRetort OMN_197_Y_meta with status := .full }

/-- Thunderous Retort, blue. -/
def OMN_198_B : CardDef := { thunderousRetort OMN_198_B_meta with status := .full }

/-- Core Reaction declares a living target before its start-of-action trigger resolves. -/
def coreReaction (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfActionPhase false none none {
    targets := [{ kind := .livingCard false }]
    body := .seqL [.prim (.destroy .self_),
      .prim (.dealDamageToLiving .arcane (.slot 0) (.const amount))] }]

/-- Core Reaction, red. -/
def OMN_103_R : CardDef := { coreReaction OMN_103_R_meta 4 with status := .full }

/-- Core Reaction, yellow. -/
def OMN_104_Y : CardDef := { coreReaction OMN_104_Y_meta 3 with status := .full }

/-- Core Reaction, blue. -/
def OMN_105_B : CardDef := { coreReaction OMN_105_B_meta 2 with status := .full }

/-- Astral Strike offers one mode after its controller destroys a Lightning Flow. -/
def OMN_145_R : CardDef :=
  { WTR.draftCard OMN_145_R_meta [
    .triggered .onAttack false none (some (.destroyedMatchingPermanentThisTurn lightningFlowFilter)) {
      modes := [
        { body := .prim (.draw .controller (.const 1)) },
        { body := .grant .self_ (.addPower (.const 2)) .thisChainLink },
        { body := .grant .self_ (.grantKeyword .goAgain) .thisChainLink } ] } ] with status := .full }

/-- Static Shelter can pay a resource for a Lightning Flow when defending. -/
def OMN_147_Y : CardDef :=
  { WTR.draftCard OMN_147_Y_meta [.triggered .onDefend false none none {
    body := .mayPayResources .controller 1 (.prim (.createToken .controller OMN_203.id 1)) }] with status := .full }

/-- Pitching Voltaris queues creation of one Lightning Flow. -/
def OMN_000_B : CardDef :=
  { WTR.draftCard OMN_000_B_meta [.triggered .onPitch false none none {
      body := .prim (.createToken .controller OMN_203.id 1) }] with status := .full }

/-- Elliptical Conflux leaves an Embodiment of Lightning. -/
def OMN_034_Y : CardDef :=
  { wardDeparture OMN_034_Y_meta ELE.ELE_110.id with status := .full }

/-- Nourishing Glow gains one life when it enters the arena. -/
def OMN_038_B : CardDef :=
  { WTR.draftCard OMN_038_B_meta [.triggered .onEnterArena false none none {
      body := .prim (.gainLife .controller (.const 1)) }] with status := .full }

/-- Pay two resources, tap Aurora and sacrifice a Lightning Flow to make an Embodiment. -/
def auroraEmbodiment (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false { resources := 2 }
    [{ cost := .tapSource }, { cost := .destroyPermanent lightningFlowFilter 1 }] none false {
      body := .prim (.createToken .controller ELE.ELE_110.id 1) }]

/-- Aurora, Legacy of Tempest. -/
def OMN_047 : CardDef := { auroraEmbodiment OMN_047_meta with status := .full }

/-- Aurora, Emissary of Lightning. -/
def OMN_048 : CardDef := { auroraEmbodiment OMN_048_meta with status := .full }

/-- Oscilio discards a card, creates a Ponder, and may play the discarded instant from graveyard this turn. -/
def oscilioDiscard (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false { resources := 1 }
    [{ cost := .tapSource }, { cost := .destroyPermanent lightningFlowFilter 1 }] none false {
      body := .seqL [
        .discardChosen .controller .any .any (.prim (.prepareGraveyardPlay .allowDiscardedInstant)) .nop,
        .prim (.createToken .controller DYN.DYN_244.id 1) ] }]

/-- Oscilio, Forked Continuum. -/
def OMN_094 : CardDef := { oscilioDiscard OMN_094_meta with status := .full }

/-- Oscilio, Scion of the Third Age. -/
def OMN_095 : CardDef := { oscilioDiscard OMN_095_meta with status := .full }

/-- Deal four arcane damage to the declared living target. Starfall also leaves a Lightning Flow. -/
def lightningOverload (base : CardDef) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .livingCard }]
    body := .seqL [
      .prim (.dealDamageToLiving .arcane (.slot 0) (.const 4)),
      .ifThen .instantEnteredGraveyardThisTurn (.prim (.createToken .controller OMN_203.id 1)) .nop ] })

/-- Lightning Overload, red. -/
def OMN_115_R : CardDef := { lightningOverload OMN_115_R_meta with status := .full }

/-- Lightning Overload, yellow. -/
def OMN_116_Y : CardDef := { lightningOverload OMN_116_Y_meta with status := .full }

/-- Lightning Overload, blue. -/
def OMN_117_B : CardDef := { lightningOverload OMN_117_B_meta with status := .full }

/-- Tap the Third Eye and sacrifice a Ponder to draw a card. -/
def OMN_140 : CardDef :=
  let ponder : CardFilter := { nameIn := ["Ponder"] }
  { WTR.draftCard OMN_140_meta [.activated .instant false { resources := 1 }
      [{ cost := .tapSource }, { cost := .destroyPermanent ponder 1 }] none false {
        body := .prim (.draw .controller (.const 1)) }] with status := .full }

/-- Sigil of Astral Flow expires at its controller's action phase and rewards any arena departure. -/
def OMN_199_B : CardDef :=
  { WTR.draftCard OMN_199_B_meta [
      .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) },
      .triggered .onLeaveArena false none none { body := .prim (.createToken .controller OMN_203.id 1) } ]
    with status := .full }

/-- Volzar pays its tap cost to Amp after an instant entered its controller's graveyard. -/
def OMN_096 : CardDef :=
  { WTR.draftCard OMN_096_meta [.activated .instant false {} [{ cost := .tapSource }]
      (some .instantEnteredGraveyardThisTurn) false {
        body := .prim (.amp .controller 1) }] with status := .full }

/-- Browbeat checks the current hand size throughout the combat link. -/
def OMN_213_B : CardDef :=
  { WTR.draftCard OMN_213_B_meta [
      .static_ none .self_ (.addPower (.handCount .controller)) ] with status := .full }

/-- Rush of Power grows while it has Go Again and deals one arcane damage on a hero hit. -/
def rushOfPower (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .static_ none .self_ (.addPowerWithKeyword .goAgain 1),
    .triggered .onHitHero false none none {
      body := .prim (.dealDamage .arcane .defendingHero (.const 1)) } ]

/-- Rush of Power, red. -/
def OMN_068_R : CardDef := { rushOfPower OMN_068_R_meta with status := .full }

/-- Rush of Power, yellow. -/
def OMN_069_Y : CardDef := { rushOfPower OMN_069_Y_meta with status := .full }

/-- Rush of Power, blue. -/
def OMN_070_B : CardDef := { rushOfPower OMN_070_B_meta with status := .full }

/-- Beckoning Brilliance discounts the controller's next instant card on this link. -/
def OMN_148_R : CardDef :=
  { WTR.draftCard OMN_148_R_meta [.triggered .onAttack false none none {
      body := .prim (.discountCardPlaysOnLink { types := [.instant] } 1 .controllersNext) }] with status := .full }

/-- Flow Through strengthens a Lightning attack and adds a Lightning Flow on its hit. -/
def OMN_158_B : CardDef :=
  let lightning : CardFilter := { supertypes := [.talent .lightning] }
  let target := ModScope.obj (.slot 0)
  let reward := Effect.prim (.createToken .controller OMN_203_meta.id 1)
  { WTR.draftCard OMN_158_B_meta [] (some {
    targets := [{ kind := .anyAttack, filter := lightning }]
    body := Effect.seqL [
      .grant target (.addPower (.const 1)) .thisChainLink,
      .grant target (.grantTrigger .onHit none reward) .thisChainLink ] }) with status := .full }

/-- Destroy a matching token controlled by the hero hit by this attack. -/
def destroyHitToken (base : CardDef) (filter : CardFilter) (quickstrike : Bool) : CardDef :=
  let hit := Ability.triggered .onHitHero false none none {
    body := .destroyPermanentChoice .controller filter false .nop .nop (some .defendingHero) }
  let power := Ability.static_ none .self_ (.addPowerWithKeyword .goAgain 1)
  WTR.draftCard base (hit :: if quickstrike then [power] else [])

/-- Destructive Fleetfoot, red. -/
def OMN_062_R : CardDef := { destroyHitToken OMN_062_R_meta { types := [.token], subtypes := [.aura] } true with status := .full }

/-- Destructive Fleetfoot, yellow. -/
def OMN_063_Y : CardDef := { destroyHitToken OMN_063_Y_meta { types := [.token], subtypes := [.aura] } true with status := .full }

/-- Destructive Fleetfoot, blue. -/
def OMN_064_B : CardDef := { destroyHitToken OMN_064_B_meta { types := [.token], subtypes := [.aura] } true with status := .full }

/-- Rift Breaker, red. -/
def OMN_155_R : CardDef := { destroyHitToken OMN_155_R_meta { types := [.token], nameIn := ["Lightning Flow"] } false with status := .full }

/-- Rift Breaker, yellow. -/
def OMN_156_Y : CardDef := { destroyHitToken OMN_156_Y_meta { types := [.token], nameIn := ["Lightning Flow"] } false with status := .full }

/-- Rift Breaker, blue. -/
def OMN_157_B : CardDef := { destroyHitToken OMN_157_B_meta { types := [.token], nameIn := ["Lightning Flow"] } false with status := .full }

/-- The first matching card gains Go Again, and the next printed number of attacks check it live. -/
def quickSuccession (base : CardDef) (count : Nat) : CardDef :=
  let matching := { CardFilter.attackAction with anySupertypes := [.class_ .runeblade, .talent .lightning] }
  WTR.draftCard base [] (some { body := .seqL [
    .grant (.nextCardPlayed matching) (.grantKeyword .goAgain) .thisTurn,
    .grant (.nextAttacks .any count) (.addPowerWithKeyword .goAgain 1) .thisTurn ] })

/-- Quick Succession, red. -/
def OMN_083_R : CardDef := { quickSuccession OMN_083_R_meta 3 with status := .full }

/-- Quick Succession, yellow. -/
def OMN_084_Y : CardDef := { quickSuccession OMN_084_Y_meta 2 with status := .full }

/-- Quick Succession, blue. -/
def OMN_085_B : CardDef := { quickSuccession OMN_085_B_meta 1 with status := .full }

/-- Every positive damage event to a hero can declare one of that hero’s auras. -/
def OMN_087_R : CardDef :=
  { WTR.draftCard OMN_087_R_meta [.triggered (.onDealDamage 1 true) false none none {
    targets := [{ kind := .aura .defendingHero }]
    body := .prim (.destroy (.slot 0)) }] with status := .full }

/-- Create one Ponder for each hero after gathering their private hand selections. -/
def clearConscience (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onHitHero false none none { body := .seqL [
    .prim (.eachHeroBottomsCard false), .prim (.eachHeroCreatesToken DYN.DYN_244.id) ] }]

/-- Clear Conscience, red. -/
def OMN_041_R : CardDef := { clearConscience OMN_041_R_meta with status := .full }

/-- Clear Conscience, yellow. -/
def OMN_042_Y : CardDef := { clearConscience OMN_042_Y_meta with status := .full }

/-- Clear Conscience, blue. -/
def OMN_043_B : CardDef := { clearConscience OMN_043_B_meta with status := .full }

/-- A pooled shield with one token awarded on its first positive prevention. -/
def rewardedShield (amount : Nat) (token : CardId) : Effect :=
  .prim (.preventNextDamage .controller (.const amount) .thisTurn none (some token))

/-- Destroy equipment for one point of prevention and a token if it works. -/
def preventionEquipment (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.activated .instant false { resources := 2 } [{ cost := .destroySelf }] none false {
    body := rewardedShield 1 token }]

/-- Constella Tiara gives a Ponder when its shield prevents damage. -/
def OMN_142 : CardDef := { preventionEquipment OMN_142_meta DYN.DYN_244.id with status := .full }

/-- Starflow Robes gives a Lightning Flow when its shield prevents damage. -/
def OMN_143 : CardDef := { preventionEquipment OMN_143_meta OMN_203.id with status := .full }

/-- Laced Lightning gives an Embodiment of Lightning when its shield prevents damage. -/
def OMN_144 : CardDef := { preventionEquipment OMN_144_meta ELE.ELE_110.id with status := .full }

/-- Pay one resource and discard this card to set a shield with a Lightning Flow reward. -/
def glideThroughStarlight (base : CardDef) : CardDef :=
  WTR.draftCard base [.activated .instant false { resources := 1 } [{ cost := .discardSelf }] none false {
    body := rewardedShield 1 OMN_203.id }]

/-- Glide Through Starlight, red. -/
def OMN_169_R : CardDef := { glideThroughStarlight OMN_169_R_meta with status := .full }

/-- Glide Through Starlight, yellow. -/
def OMN_170_Y : CardDef := { glideThroughStarlight OMN_170_Y_meta with status := .full }

/-- Glide Through Starlight, blue. -/
def OMN_171_B : CardDef := { glideThroughStarlight OMN_171_B_meta with status := .full }

/-- Calmveil pays its printed cost to set a pooled Lightning Flow shield. -/
def calmveil (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [] (some { body := rewardedShield amount OMN_203.id })

/-- Calmveil of Volthaven, red. -/
def OMN_184_R : CardDef := { calmveil OMN_184_R_meta 3 with status := .full }

/-- Calmveil of Volthaven, yellow. -/
def OMN_185_Y : CardDef := { calmveil OMN_185_Y_meta 2 with status := .full }

/-- Calmveil of Volthaven, blue. -/
def OMN_186_B : CardDef := { calmveil OMN_186_B_meta 1 with status := .full }

/-- Holo effects use one named counter on physical arena objects. -/
def holoCounter : CounterKind := .named "holo"

/-- Fractal Creation can copy an Aura when the attack hits a hero or ally. -/
def OMN_040_B : CardDef :=
  let copy := Effect.prim (.transform (.copyPermanentAsToken { subtypes := [.aura] }))
  { WTR.draftCard OMN_040_B_meta [
    .triggered .onHit false none none { body := .may copy .nop } ] with status := .full }

/-- Fingers of Fragmentation strengthens a target attack after it has fragmented. -/
def OMN_039 : CardDef :=
  { WTR.draftCard OMN_039_meta [
      .activated .instant false { resources := 2 } [{ cost := .destroySelf }] none false {
        targets := [{ kind := .attackOnChainOrQueue, filter := { CardFilter.attackAction with requiresResolvedFragment := true } }]
        body := .grant (.obj (.slot 0)) (.addPower (.const 2)) .thisChainLink }] with status := .full }

/-- Starfield Veil gives the next aura played this turn a holo counter as it enters. -/
def OMN_248 : CardDef :=
  { WTR.draftCard OMN_248_meta [
      .activated .instant false {} [{ cost := .destroySelf }] (some .anyAttackFragmentedThisTurn) false {
        body := .grant (.nextCardPlayed { subtypes := [.aura] }) (.playedCardEntryCounter holoCounter) .thisTurn }]
    with status := .full }

/-- Starfield Carapace prepares one Aphrodias to fire for less and create Lightning Flow on damage. -/
def OMN_249 : CardDef :=
  let aphrodias : CardFilter := { nameIn := ["Aphrodias"], types := [.weapon] }
  { WTR.draftCard OMN_249_meta [
    .activated .instant false {} [{ cost := .destroySelf }] none false {
      body := .prim (.equipmentOperation (.preparePermanentDamageAbility aphrodias 1 OMN_203.id)) } ]
    with status := .full }

/-- Aphrodias can fire after an Aura enters with a holo counter under its controller. -/
def OMN_003 : CardDef :=
  { WTR.draftCard OMN_003_meta [
    .activated .instant false { resources := 1 } [{ cost := .tapSource }] (some .holoAuraEnteredThisTurn) false {
      targets := [{ kind := .hero }]
      body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 2)) } ] with status := .full }

/-- Banish an unmarked Lightning aura as a cost and return that card with a holo counter. -/
def zyggyFlicker (base : CardDef) : CardDef :=
  let aura : CardFilter := { supertypes := [.talent .lightning], subtypes := [.aura] }
  WTR.draftCard base [.activated .instant false { resources := 2 }
    [{ cost := .tapSource }, { cost := .destroyPermanent lightningFlowFilter 1 },
      { cost := .banishControlledPermanent aura holoCounter }] none false {
      body := .prim (.transform (.returnActivationBanishedPermanent holoCounter)) }]

/-- Zyggy Starlight. -/
def OMN_001 : CardDef := { zyggyFlicker OMN_001_meta with status := .full }

/-- Zyggy. -/
def OMN_002 : CardDef := { zyggyFlicker OMN_002_meta with status := .full }

/-- Blink the exact Lightning aura and put a holo counter on its returned instance. -/
def holoFlicker : Effect :=
  .prim (.flickerAura { subtypes := [.aura], supertypes := [.talent .lightning] } holoCounter)

/-- Flicker Reality can blink another controlled Lightning aura when it leaves. -/
def OMN_005_B : CardDef := { WTR.draftCard OMN_005_B_meta [
    .triggered .onLeaveArena false none none { body := holoFlicker } ] with status := .full }

/-- Blink of an Eye can blink an aura after its Fragment event. -/
def OMN_006_R : CardDef := { onFragment OMN_006_R_meta holoFlicker with status := .full }

/-- A holo counter changes the amount of one Ward shield. -/
def holoWard (amount : Nat) : Ability := .static_ none .self_ (.wardWithCounter holoCounter amount 1)

/-- This shield has no printed effect beyond its variable Ward. -/
def holoShield (base : CardDef) (amount : Nat) : CardDef := WTR.draftCard base [holoWard amount]

/-- Holo Shield, red. -/
def OMN_030_R : CardDef := { holoShield OMN_030_R_meta 4 with status := .full }

/-- Holo Shield, yellow. -/
def OMN_031_Y : CardDef := { holoShield OMN_031_Y_meta 3 with status := .full }

/-- Holo Shield, blue. -/
def OMN_032_B : CardDef := { holoShield OMN_032_B_meta 2 with status := .full }

/-- Space Dust's departure declares a hero for one arcane damage. -/
def corrosiveSpaceDust (base : CardDef) (amount : Nat) : CardDef :=
  WTR.draftCard base [holoWard amount, .triggered .onLeaveArena false none none {
    targets := [{ kind := .hero }]
    body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) }]

/-- Corrosive Space Dust, red. -/
def OMN_012_R : CardDef := { corrosiveSpaceDust OMN_012_R_meta 4 with status := .full }

/-- Corrosive Space Dust, yellow. -/
def OMN_013_Y : CardDef := { corrosiveSpaceDust OMN_013_Y_meta 3 with status := .full }

/-- Corrosive Space Dust, blue. -/
def OMN_014_B : CardDef := { corrosiveSpaceDust OMN_014_B_meta 2 with status := .full }

/-- Auric Shards can declare a public Fragment attack and recheck its holo counter on resolution. -/
def auricShards (base : CardDef) (amount : Nat) : CardDef :=
  let power (bonus : Nat) := Effect.grant (.obj (.slot 0)) (.addPower (.const bonus)) .thisChainLink
  WTR.draftCard base [.triggered .onEnterArena false none none {
    targets := [{ kind := .attackOnChainOrQueue, filter := { keywords := [.fragment] }, minCount := 0 }]
    body := .ifThen (.sourceCounterLt holoCounter 1) (power 1) (power amount) }]

/-- Auric Shards, red. -/
def OMN_027_R : CardDef := { auricShards OMN_027_R_meta 4 with status := .full }

/-- Auric Shards, yellow. -/
def OMN_028_Y : CardDef := { auricShards OMN_028_Y_meta 3 with status := .full }

/-- Auric Shards, blue. -/
def OMN_029_B : CardDef := { auricShards OMN_029_B_meta 2 with status := .full }

/-- Create the conditional Quickstrike ability and the first qualifying damage trigger. -/
def quickstrikeDamage (base : CardDef) (power : Int) (event : Trigger) (reward : Effect) : CardDef :=
  let bonus := if power == 0 then [] else [.static_ none .self_ (.addPowerWithKeyword .goAgain power)]
  WTR.draftCard base (bonus ++ [
    .triggered (.onAttackWithKeyword .goAgain true) false none none {
      body := .prim (.dealDamage .arcane .defendingHero (.const 1)) },
    .triggered event true none none { body := reward } ])

/-- Scorpio attacks while its controller has a Lightning attack still on the chain. -/
def OMN_049 : CardDef :=
  { WTR.draftCard OMN_049_meta [
    .activated .action false { actionPoints := 1 } [{ cost := .tapSource }]
      (some (.controlsAttackWithSupertype (.talent .lightning))) false { body := .prim .weaponAttack },
    .triggered .onHitHero false none none {
      body := .prim (.dealDamage .arcane .defendingHero (.const 1)) } ] with status := .full }

/-- Snap Fingers lets one controlled Lightning attack action on the active link deal arcane damage. -/
def OMN_050 : CardDef :=
  let source : TargetSpec := {
    kind := .activeControlledAttackAction, filter := { supertypes := [.talent .lightning] } }
  { WTR.draftCard OMN_050_meta [
    .activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {
      targets := [source]
      body := .prim (.arcaneDamageToMany (.fromActiveAttackAction (.slot 0) 1)) } ] with status := .full }

/-- Gauntlet of Sword and Sorcery gives the next attack an arcane strike and a bonus for actual damage. -/
def OMN_086 : CardDef :=
  let before : VarId := ⟨0⟩
  let damage : Effect := .bindNumber before .sourceArcaneDamage (.seqL [
    .prim (.dealDamageToLiving .arcane (.slot 0) (.const 1)),
    .grant .self_ (.addPower (.sourceArcaneDamageSince before (some 1))) .thisChainLink ])
  let strike := ContinuousMod.grantTrigger .onAttack none damage [{ kind := .livingCard true }]
  { WTR.draftCard OMN_086_meta [
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .tapSource }, { cost := .tapHero }]
      none true { body := .grant (.nextCardPlayed .attackAction) strike .thisTurn } ] with status := .full }

/-- Tempestuous Kiss makes the damaged hero discard one card. -/
def OMN_051_R : CardDef :=
  { quickstrikeDamage OMN_051_R_meta 1 (.onDealDamage 1 true)
      (.prim (.discardChoice .defendingHero .any (.const 1))) with status := .full }

/-- Dashing Flashfoot creates an Embodiment of Lightning. -/
def OMN_053_Y : CardDef :=
  { quickstrikeDamage OMN_053_Y_meta 1 (.onDealDamage 1 true)
      (.prim (.createToken .controller ELE.ELE_110.id 1)) with status := .full }

/-- Electryn Mindmeld may return an instant from its controller's graveyard. -/
def OMN_054_Y : CardDef :=
  { quickstrikeDamage OMN_054_Y_meta 1 (.onDealDamage 1 true)
      (.prim (.putGraveyardCardOnDeck .controller { types := [.instant] } true true)) with status := .full }

/-- Prophetic Quickstep creates a Ponder. -/
def OMN_055_Y : CardDef :=
  { quickstrikeDamage OMN_055_Y_meta 1 (.onDealDamage 1 true)
      (.prim (.createToken .controller DYN.DYN_244.id 1)) with status := .full }

/-- Singeing Flowstride, red. -/
def OMN_071_R : CardDef :=
  { quickstrikeDamage OMN_071_R_meta 0 (.onDealDamage 1 true)
      (.prim (.createToken .controller OMN_203.id 1)) with status := .full }

/-- Singeing Flowstride, yellow. -/
def OMN_072_Y : CardDef :=
  { quickstrikeDamage OMN_072_Y_meta 0 (.onDealDamage 1 true)
      (.prim (.createToken .controller OMN_203.id 1)) with status := .full }

/-- Singeing Flowstride, blue. -/
def OMN_073_B : CardDef :=
  { quickstrikeDamage OMN_073_B_meta 0 (.onDealDamage 1 true)
      (.prim (.createToken .controller OMN_203.id 1)) with status := .full }

/-- Stunning Swipe, red. -/
def OMN_074_R : CardDef :=
  { quickstrikeDamage OMN_074_R_meta 0 (.onDealDamageToHeroWithTalent .lightning)
      (.prim (.tapHeroOrPermanent .defendingHero { types := [.weapon] })) with status := .full }

/-- Stunning Swipe, yellow. -/
def OMN_075_Y : CardDef :=
  { quickstrikeDamage OMN_075_Y_meta 0 (.onDealDamageToHeroWithTalent .lightning)
      (.prim (.tapHeroOrPermanent .defendingHero { types := [.weapon] })) with status := .full }

/-- Stunning Swipe, blue. -/
def OMN_076_B : CardDef :=
  { quickstrikeDamage OMN_076_B_meta 0 (.onDealDamageToHeroWithTalent .lightning)
      (.prim (.tapHeroOrPermanent .defendingHero { types := [.weapon] })) with status := .full }

/-- Keep the primary spell effect, then check Starfall with its hero declared at play time. -/
def starfallSpell (base : CardDef) (primary : Effect) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .hero }]
    body := .seqL [primary, .ifThen .instantEnteredGraveyardThisTurn
      (.prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1))) .nop] })

/-- Astral Bridge puts the top card into the graveyard before checking Starfall. -/
def OMN_098_R : CardDef :=
  { starfallSpell OMN_098_R_meta (.prim (.deckTopToGraveyard .controller 1)) with status := .full }

/-- Cosmic Suture, red. -/
def OMN_127_R : CardDef := { starfallSpell OMN_127_R_meta
  (.prim (.preventNextDamage .controller (.const 4) .thisTurn)) with status := .full }

/-- Cosmic Suture, yellow. -/
def OMN_128_Y : CardDef := { starfallSpell OMN_128_Y_meta
  (.prim (.preventNextDamage .controller (.const 3) .thisTurn)) with status := .full }

/-- Cosmic Suture, blue. -/
def OMN_129_B : CardDef := { starfallSpell OMN_129_B_meta
  (.prim (.preventNextDamage .controller (.const 2) .thisTurn)) with status := .full }

/-- Constella Contemplation creates Ponder before checking Starfall. -/
def OMN_130_Y : CardDef := { starfallSpell OMN_130_Y_meta
  (.prim (.createToken .controller DYN.DYN_244.id 1)) with status := .full }

/-- Constella Flowslide creates Lightning Flow before checking Starfall. -/
def OMN_131_Y : CardDef := { starfallSpell OMN_131_Y_meta
  (.prim (.createToken .controller OMN_203.id 1)) with status := .full }

/-- Constella Uplift readies a controlled Staff before checking Starfall. -/
def OMN_132_Y : CardDef := { starfallSpell OMN_132_Y_meta
  (.prim (.untapPermanents .controller { subtypes := [.staff] } 1 false)) with status := .full }

/-- Arcbane Grasp creates Spellbane Aegis when equipped. -/
def OMN_236_B : CardDef :=
  { WTR.draftCard OMN_236_B_meta [.triggered .onEquipped false none none {
    body := .prim (.createToken .controller DYN.DYN_246.id 1)
    }] (some { body := .prim (.equipEvo .arms) }) with status := .full }

/-- Crash Site Salvage gains Go Again on any Scrap and creates Gold when it scrapped a Cog. -/
def OMN_239_Y : CardDef :=
  let again := Effect.grant .self_ (.grantKeyword .goAgain) .thisChainLink
  let gold := Effect.prim (.createToken .controller DYN.DYN_243.id 1)
  let cog := Condition.banishedForPlayMatches { subtypes := [.cog] } 1
  { WTR.draftCard OMN_239_Y_meta [
      .triggered .onAttack false none none {
        body := .ifThen .scrappedForPlay (.seqL [again, .ifThen cog gold .nop]) .nop } ]
    with status := .full }

/-- Golden Skull counts as Gold while it is a face-up item. -/
def OMN_240_Y : CardDef :=
  { WTR.draftCard OMN_240_Y_meta [.static_ none .self_ .countsAsGold] with status := .full }

/-- Blessing of Aegis gains a life when a card enters its player's soul. -/
def OMN_244_Y : CardDef :=
  { DTD.soulEntryBlessing OMN_244_Y_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- Draco Fire prepares the next Draconic attack or generates a resource from a named graveyard pair. -/
def OMN_245_R : CardDef :=
  let draconic : CardFilter := { supertypes := [.talent .draconic] }
  { WTR.draftCard OMN_245_R_meta [
    HNT.banishNamedPairAtUpkeep "Draco Fire" (.prim (.gainResource .controller (.const 1))) ]
    (some { body := .seqL [
      .grant (.nextAttack draconic) (.addPower (.const 2)) .thisTurn,
      .grant (.nextAttack draconic) (.modifyCost (-1)) .thisTurn ] }) with status := .full }

/-- The Leech actions prepare three power and an ability for damage to a hero by the same attack. -/
def leechAttack (base : CardDef) (reward : Effect) : CardDef :=
  let scope := ModScope.nextCardPlayed .attackAction
  WTR.draftCard base [] (some { body := .seqL [
    .grant scope (.addPower (.const 3)) .thisTurn,
    .grant scope (.grantTrigger (.onDealDamage 1 true) none reward) .thisTurn ] })

/-- Leech Memory can put an attack action from its player's graveyard on the deck bottom. -/
def OMN_091_R : CardDef :=
  { leechAttack OMN_091_R_meta (.prim (.putGraveyardCardOnDeck .controller .attackAction true true))
    with status := .full }

/-- Leech Renown destroys an aura token controlled by the damaged hero. -/
def OMN_092_R : CardDef :=
  let aura : CardFilter := { types := [.token], subtypes := [.aura] }
  { leechAttack OMN_092_R_meta (.destroyPermanentChoice .controller aura false .nop .nop (some .defendingHero))
    with status := .full }

/-- Leech Vitality gives its player one life when the prepared attack damages a hero. -/
def OMN_093_R : CardDef :=
  { leechAttack OMN_093_R_meta (.prim (.gainLife .controller (.const 1))) with status := .full }

/-- On hit, Visionary of Orbits lets its controller put an instant on top of their deck. -/
def OMN_151_R : CardDef :=
  { WTR.draftCard OMN_151_R_meta [.triggered .onHit false none none {
    body := .prim (.putGraveyardCardOnDeck .controller { types := [.instant] }) }] with status := .full }

/-- Swift Pickup can recover a Shuriken Item to gain power for the current attack. -/
def OMN_231_R : CardDef :=
  { WTR.draftCard OMN_231_R_meta [.triggered .onAttack false none none {
    body := .prim (.putGraveyardCardOnDeck .controller { subtypes := [.shuriken, .item] } true true (some 1)) }]
    with status := .full }

/-- Gear Turner can search for a cog and put it directly into the arena. -/
def OMN_235_R : CardDef :=
  let search := Effect.prim (.searchDeck .controller { subtypes := [.cog] } (some 1) .arena false none)
  { WTR.draftCard OMN_235_R_meta [.triggered .onHit false none none {
    body := .may search .nop }] with status := .full }

/-- Let an entering Ward aura modify zero or one declared attack. -/
def wardAttackModifier (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.triggered .onEnterArena false none none {
    targets := [{ kind := .attackOnChainOrQueue, minCount := 0 }]
    body := .grant (.obj (.slot 0)) modifier .thisChainLink }]

/-- Crackle from Afar can strengthen an attack when it enters. -/
def OMN_036_B : CardDef := { wardAttackModifier OMN_036_B_meta (.addPower (.const 1)) with status := .full }

/-- Fleeing Starbreeze can give an attack Go Again when it enters. -/
def OMN_037_B : CardDef := { wardAttackModifier OMN_037_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Ominous Aggression uses the destruction of a controlled Aura to double its bonus. -/
def OMN_216_R : CardDef :=
  let boost (power : Int) := Effect.grant (.obj (.slot 0)) (.addPower (.const power)) .thisChainLink
  { WTR.draftCard OMN_216_R_meta [] (some {
    targets := [{ kind := .combatCard, filter := .attackAction }]
    body := .ifThen .controlledAuraDestroyedThisTurn (boost 4) (boost 2) }) with status := .full }

/-- Ominous Excavation can recover an instant and conditionally adds Ponder. -/
def OMN_217_B : CardDef :=
  let shuffle := Effect.prim (.shuffleOnePublicCard .graveyard { types := [.instant] })
  { WTR.draftCard OMN_217_B_meta [] (some { body := .seqL [
    .may shuffle .nop,
    .ifThen .controlledAuraDestroyedThisTurn (.prim (.createToken .controller DYN.DYN_244.id 1)) .nop ] })
    with status := .full }

/-- Ominous Respite gains extra life after an Aura is destroyed. -/
def OMN_218_Y : CardDef :=
  let gain (life : Int) := Effect.prim (.gainLife .controller (.const life))
  { WTR.draftCard OMN_218_Y_meta [] (some {
    body := .ifThen .controlledAuraDestroyedThisTurn (gain 3) (gain 2) }) with status := .full }

/-- Feral Instinct is discounted by an earlier successful intimidation of an opponent. -/
def OMN_229_Y : CardDef :=
  { WTR.draftCard OMN_229_Y_meta [
    .static_ (some .intimidatedOpponentThisTurn) .self_ (.modifyCost (-3)) ] with status := .full }

/-- Step Between prevents opposing instants and can deny physical damage prevention on its chain. -/
def OMN_214_R : CardDef :=
  { WTR.draftCard OMN_214_R_meta [
    .static_ none .self_ .prohibitOpposingInstantsWhileAttackingOrOnStack,
    .activated .instant false { resources := 1 } [{ cost := .tapHero }] (some .sourceAttacking) false {
      body := .seqL [
        .grant .self_ (.addPower (.const 1)) .thisCombatChain,
        .grant (.player .controller) .denyPhysicalPreventionThisCombatChain .thisCombatChain ] } ]
    with status := .full }

/-- Settle the Bill can load an arrow with increased power and an arsenal-destroying hit. -/
def OMN_237_R : CardDef :=
  { WTR.draftCard OMN_237_R_meta [] (some {
    body := .prim (.arsenalEffect (.loadHandFaceUp { subtypes := [.arrow] } (.powerAndDestroyArsenalOnHit 3))) })
    with status := .full }

/-- Induce Panic reveals one random hand card per hero before resolving the color-matching discards. -/
def OMN_246_Y : CardDef :=
  let reveal (color : ColorStrip) := Effect.prim (.privateCardMove (.revealRandomHandsByColor color))
  { WTR.draftCard OMN_246_Y_meta [
    .triggered .onDefend false none none {
      body := .chooseOne (.ofList [reveal .red, reveal .yellow, reveal .blue]) } ] with status := .full }

/-- A paid Cannon activation lets this Harpoon take a red action card from the hero it hits. -/
def OMN_241_B : CardDef :=
  let redAction : CardFilter := { types := [.action], color := some .red }
  { WTR.draftCard OMN_241_B_meta [
    .triggered .onHitHero false none (some .activatedCannonThisTurn) {
      body := .prim (.prepareGraveyardPlay (.choose .defendingHero redAction .untilEndOfNextTurn)) } ]
    with status := .full }

/-- Path of Same Ends gets Go Again from damage to its attacked hero or a paid activation. -/
def pathOfSameEnds (base : CardDef) : CardDef :=
  let goAgain := Effect.grant .self_ (.grantKeyword .goAgain) .thisChainLink
  WTR.draftCard base [
    .triggered .onAttackHero false none none {
      body := .seqL [
        .prim (.dealDamage .arcane .defendingHero (.const 1)),
        .ifThen .sourceDealtArcaneDamage goAgain .nop ] },
    .activated .instant false { resources := 1 } [] none false { body := goAgain } ]

/-- Path of Same Ends, red. -/
def OMN_065_R : CardDef := { pathOfSameEnds OMN_065_R_meta with status := .full }
/-- Path of Same Ends, yellow. -/
def OMN_066_Y : CardDef := { pathOfSameEnds OMN_066_Y_meta with status := .full }
/-- Path of Same Ends, blue. -/
def OMN_067_B : CardDef := { pathOfSameEnds OMN_067_B_meta with status := .full }

/-- A wizard spell offers to tap its hero for a reward after dealing positive arcane damage. -/
def arcaneThenTapHero (base : CardDef) (damage : Nat) (reward : Effect) : CardDef :=
  WTR.draftCard base [] (some {
    targets := [{ kind := .livingCard }]
    body := .seqL [
      .prim (.dealDamageToLiving .arcane (.slot 0) (.const damage)),
      .ifThen .sourceDealtArcaneDamage (.mayTapPermanent { types := [.hero] } reward) .nop ] })

/-- Enion Surge offers to tap the caster's hero for a Lightning Flow if damage was dealt. -/
def enionSurge (base : CardDef) (damage : Nat) : CardDef :=
  arcaneThenTapHero base damage (.prim (.createToken .controller OMN_203.id 1))

/-- Enion Surge, red. -/
def OMN_112_R : CardDef := { enionSurge OMN_112_R_meta 3 with status := .full }
/-- Enion Surge, yellow. -/
def OMN_113_Y : CardDef := { enionSurge OMN_113_Y_meta 2 with status := .full }
/-- Enion Surge, blue. -/
def OMN_114_B : CardDef := { enionSurge OMN_114_B_meta 1 with status := .full }

/-- Pay one resource up to twice per turn to strengthen this attack and create Lightning Flow on hit. -/
def flowingAttack (base : CardDef) : CardDef :=
  let card := WTR.draftCard base [
    .activated .instant false { resources := 1 } [] none false {
      body := .grant .self_ (.addPower (.const 1)) .thisChainLink },
    .triggered .onHit false none none { body := .prim (.createToken .controller OMN_203.id 1) } ]
  { card with front := { card.front with activationLimits := [(0, 2)] } }

/-- Flowing Stormstrike. -/
def OMN_152_R : CardDef := { flowingAttack OMN_152_R_meta with status := .full }
/-- Meteoric Rise. -/
def OMN_153_R : CardDef := { flowingAttack OMN_153_R_meta with status := .full }
/-- Voltic Impact. -/
def OMN_154_R : CardDef := { flowingAttack OMN_154_R_meta with status := .full }

/-- Arcanic Cunning prevents one arcane damage per event while attacking, defending, or on the stack. -/
def arcanicCunning (card : CardDef) : CardDef :=
  WTR.draftCard card [.static_ none .self_ (.preventDamagePerEvent 1 (some .arcane) true)]

/-- Arcanic Cunning, red. -/
def OMN_088_R : CardDef := { arcanicCunning OMN_088_R_meta with status := .full }
/-- Arcanic Cunning, yellow. -/
def OMN_089_Y : CardDef := { arcanicCunning OMN_089_Y_meta with status := .full }
/-- Arcanic Cunning, blue. -/
def OMN_090_B : CardDef := { arcanicCunning OMN_090_B_meta with status := .full }

/-- Livewire Press gives a Lightning attack action a four-damage trigger on hero hit. -/
def OMN_159_R : CardDef :=
  let lightning := { CardFilter.attackAction with supertypes := [.talent .lightning] }
  let hit := Effect.prim (.dealDamage .physical .defendingHero (.const 4))
  { WTR.draftCard OMN_159_R_meta [] (some {
      targets := [{ kind := .anyAttack, filter := lightning }]
      body := .grant (.obj (.slot 0)) (.grantTrigger .onHitHero none hit) .thisChainLink })
    with status := .full }

/-- Target a Lightning attack and optionally spend a controlled Lightning Flow in place of resources. -/
def stormReaction (base : CardDef) (modifier : ContinuousMod) : CardDef :=
  let lightning : CardFilter := { supertypes := [.talent .lightning] }
  WTR.draftCard base [] (some {
    targets := [{ kind := .anyAttack, filter := lightning }]
    permanentsInsteadOfResources := [(lightningFlowFilter, 1)]
    body := .grant (.obj (.slot 0)) modifier .thisChainLink })

/-- Stormshard strengthens the declared Lightning attack. -/
def OMN_190_R : CardDef := { stormReaction OMN_190_R_meta (.addPower (.const 3)) with status := .full }

/-- Stormshatter weakens the declared Lightning attack. -/
def OMN_191_Y : CardDef := { stormReaction OMN_191_Y_meta (.addPower (.const (-3))) with status := .full }

/-- Stormwhirl gives the declared Lightning attack Go Again. -/
def OMN_192_B : CardDef := { stormReaction OMN_192_B_meta (.grantKeyword .goAgain) with status := .full }

/-- Flowshard Elemental can discard an instant to create a Lightning Flow and gain Go Again. -/
def OMN_149_R : CardDef :=
  let instant : CardFilter := { types := [.instant] }
  let reward := Effect.seqL [
    .prim (.createToken .controller OMN_203.id 1),
    .grant .self_ (.grantKeyword .goAgain) .thisChainLink ]
  { WTR.draftCard OMN_149_R_meta [.triggered .onAttack false none none {
      body := .ifThen (.zoneCountGe .controller .hand instant 1)
        (.may (.discardChosen .controller instant instant reward .nop) .nop) .nop }]
    with status := .full }

/-- A Bit off the Side grants each controlled Axe a discard trigger for the turn. -/
def OMN_243_R : CardDef :=
  let axes := ModScope.arenaObjectsOfType .controller .weapon (some .axe)
  let discard := Effect.prim (.discardChoice .defendingHero .any (.const 1))
  { WTR.draftCard OMN_243_R_meta [] (some {
    body := .grant axes (.grantTrigger .onHitHero none discard) .thisTurn }) with status := .full }

/-- Starfield Touch can untap a controlled Aphrodias after paying its activation cost. -/
def OMN_250 : CardDef := { WTR.draftCard OMN_250_meta [
  .activated .instant false { resources := 1 } [{ cost := .destroySelf }] none false {
    body := .prim (.untapPermanents .controller { nameIn := ["Aphrodias"] } 1 false) } ]
  with status := .full }

/-- Tap Lessons Past can recover an instant to the bottom of the deck after damage. -/
def tapLessonsPast (base : CardDef) (amount : Nat) : CardDef :=
  arcaneThenTapHero base amount (.prim (.putGraveyardCardOnDeck .controller { types := [.instant] } true false))

/-- Tap Lessons Past, red. -/
def OMN_124_R : CardDef := { tapLessonsPast OMN_124_R_meta 4 with status := .full }
/-- Tap Lessons Past, yellow. -/
def OMN_125_Y : CardDef := { tapLessonsPast OMN_125_Y_meta 3 with status := .full }
/-- Tap Lessons Past, blue. -/
def OMN_126_B : CardDef := { tapLessonsPast OMN_126_B_meta 2 with status := .full }

/-- Aethersling can get Go Again after it deals damage. -/
def OMN_134_R : CardDef := { arcaneThenTapHero OMN_134_R_meta 4
  (.grant .self_ (.grantKeyword .goAgain) .thisTurn) with status := .full }

/-- Nucleus Aetherbolt declares both recipients before either damage event. -/
def OMN_135_R : CardDef := { WTR.draftCard OMN_135_R_meta [] (some {
  targets := [{ kind := .livingCard }, { kind := .livingCard }]
  body := .seqL [
    .prim (.dealDamageToLiving .arcane (.slot 0) (.const 3)),
    .ifThen .sourceDealtArcaneDamage
      (.mayTapPermanent { types := [.hero] }
        (.prim (.arcaneDamageToMany (.fromHeroToLiving (.slot 1) 1)))) .nop ] }) with status := .full }

/-- Turn to Mindfire can create a Ponder once it deals damage. -/
def OMN_136_R : CardDef := { arcaneThenTapHero OMN_136_R_meta 5
  (.prim (.createToken .controller DYN.DYN_244.id 1)) with status := .full }

/-- Echoflash is the source of the played spell; its controller's hero is the source of the graveyard trigger. -/
def OMN_099_Y : CardDef := { WTR.draftCard OMN_099_Y_meta [
  .triggered .onEnterGraveyard false none none {
    targets := [{ kind := .hero }]
    body := .prim (.arcaneDamageToMany (.fromHero (.ownerOfSlot 0) 1)) } ] (some {
    targets := [{ kind := .hero }]
    body := .prim (.dealDamage .arcane (.ownerOfSlot 0) (.const 1)) }) with status := .full }

/-- Spellbane Sigil expires at the start of the controller's action phase. -/
def OMN_201_B : CardDef := { WTR.draftCard OMN_201_B_meta [
    .triggered .onStartOfActionPhase false none none { body := .prim (.destroy .self_) } ]
  with status := .full }

/-- The shared OMN draft and sealed macro is handled by the game configuration and setup. -/
def OMN_227 : CardDef := { OMN_227_meta with status := .full }

/-- Plutonic Starplate gains a resource for the first Lightning card played during each opponent's turn. -/
def OMN_141 : CardDef :=
  { WTR.draftCard OMN_141_meta [
      .triggered (.onFirstOffTurnPlayWithSupertype (.talent .lightning)) false none none {
        body := .prim (.gainResource .controller (.const 1)) } ]
    with status := .full }

/-- Flowstate Embodiment lets its controller choose either token after an instant on this link. -/
def OMN_146_R : CardDef :=
  { WTR.draftCard OMN_146_R_meta [.triggered .onPlayInstantOnActiveAttackLink false none none {
      body := .prim (.chooseTokenToCreate .controller [ELE.ELE_110.id, OMN_203.id]) }]
    with status := .full }

/-- Boots of Omnis Ward gain defense after received arcane damage and can create a one-point shield. -/
def OMN_204 : CardDef :=
  { WTR.draftCard OMN_204_meta [
      .static_ (some .receivedArcaneDamageThisTurn) .self_ (.addDefense (.const 1)),
      .activated .instant false {} [{ cost := .tapHero }, { cost := .destroySelf }] none false {
        body := .prim (.preventDamageOnce .controller (.const 1)) } ]
    with status := .full }

/-- Fortitude of Anvilheim returns an action card defending a weapon attack. -/
def OMN_242 : CardDef :=
  let body : Effect := .prim (.chooseDefendingCardMove (.returnToHand true (onlyWeaponAttacks := true))
    { types := [.action] })
  { WTR.draftCard OMN_242_meta [
      .activated .attackReaction false { resources := 2 } [{ cost := .tapHero }, { cost := .destroySelf }]
        none false { body } ] with status := .full }

/-- Unmake the Underlings turns a graveyard Ally face down or destroys an Ally it hits. -/
def OMN_228_B : CardDef :=
  { WTR.draftCard OMN_228_B_meta [
    .triggered .onAttackHero false none none {
      body := .prim (.concealPublicCards (.choose {
        scope := .graveyard (some .defendingHero), filter := { subtypes := [.ally] }, limit := 1 } [])) },
    .triggered .onHitAlly false none none {
      body := .prim (.attackHitReward .destroyHitAlly) } ] with status := .full }

/-- Arcanic Reproach answers the turn's first opposing damage and consumes a controlled Aura. -/
def OMN_052_B : CardDef :=
  let lightning : CardFilter := { supertypes := [.talent .lightning] }
  { WTR.draftCard OMN_052_B_meta [
    .triggered .onFirstOpposingHeroDamageThisTurn false none none {
      body := .prim (.revealHandSubset .controller 1 false
        (.optionalArcaneFromMatchingCard lightning .defendingHero)) },
    .triggered .onStartOfActionPhase false none none {
      body := .destroyPermanentChoice .controller { subtypes := [.aura] } false .nop .nop } ]
    with status := .full }

/-- Tempt Over borrows an Aura token until the last step of the turn. -/
def OMN_215_Y : CardDef :=
  { WTR.draftCard OMN_215_Y_meta [
    .triggered .onAttackHero false none none {
      body := .prim (.permanentControl (.takeAuraTokenUntilEnd .defendingHero)) } ] with status := .full }

/-- Beckon Steel grants the sword an on-hit Sharpen and a possible generated attack. -/
def OMN_238_B : CardDef :=
  let swordAttack : CardFilter := {
    isWeaponAttack := true, subtypes := [.sword], requiresOnCombatChain := true }
  let afterHit := Effect.seqL [
    .prim (.sharpen (.slot 0)),
    .ifThen (.targetWeaponCounterGe .plusOnePower 3) (.prim (.arenaAttack .sword)) .nop ]
  { WTR.draftCard OMN_238_B_meta [] (some {
      targets := [{ kind := .attackOnChainOrQueue, filter := swordAttack }]
      body := .grant (.obj (.slot 0)) (.grantTrigger .onHit none afterHit) .thisChainLink }) with
    status := .full }

/-- Logical cards introduced with Omens of the Third Age. -/
def omnCards : List CardDef :=
  let overrides : List CardDef := [
  OMN_052_B, OMN_215_Y, OMN_228_B, OMN_238_B,
  OMN_141, OMN_146_R, OMN_204, OMN_214_R, OMN_099_Y, OMN_124_R, OMN_125_Y, OMN_126_B, OMN_134_R, OMN_135_R, OMN_136_R, OMN_149_R, OMN_201_B, OMN_227, OMN_242, OMN_243_R, OMN_250,
    OMN_159_R, OMN_190_R, OMN_191_Y, OMN_192_B,
    OMN_088_R, OMN_089_Y, OMN_090_B,
    OMN_065_R, OMN_066_Y, OMN_067_B, OMN_112_R, OMN_113_Y, OMN_114_B,
    OMN_152_R, OMN_153_R, OMN_154_R, OMN_237_R, OMN_241_B,
  OMN_216_R, OMN_217_B, OMN_218_Y, OMN_229_Y,
  OMN_036_B, OMN_037_B,
  OMN_098_R, OMN_151_R, OMN_231_R, OMN_232_B, OMN_233_B, OMN_234_B, OMN_235_R,
  OMN_091_R, OMN_092_R, OMN_093_R,
  OMN_245_R, OMN_246_Y, OMN_247,
  OMN_244_Y,
  OMN_049, OMN_050, OMN_086, OMN_094, OMN_095, OMN_051_R, OMN_053_Y, OMN_054_Y, OMN_055_Y, OMN_071_R, OMN_072_Y, OMN_073_B, OMN_074_R, OMN_075_Y, OMN_076_B,
  OMN_127_R, OMN_128_Y, OMN_129_B, OMN_130_Y, OMN_131_Y, OMN_132_Y,
  OMN_236_B, OMN_239_Y, OMN_240_Y,
  OMN_001, OMN_002, OMN_003, OMN_005_B, OMN_006_R, OMN_012_R, OMN_013_Y, OMN_014_B, OMN_027_R, OMN_028_Y, OMN_029_B, OMN_030_R, OMN_031_Y, OMN_032_B,
  OMN_142, OMN_143, OMN_144, OMN_169_R, OMN_170_Y, OMN_171_B, OMN_184_R, OMN_185_Y, OMN_186_B,
  OMN_041_R, OMN_042_Y, OMN_043_B,
  OMN_083_R, OMN_084_Y, OMN_085_B, OMN_087_R,
  OMN_059_R, OMN_060_Y, OMN_061_B, OMN_062_R, OMN_063_Y, OMN_064_B, OMN_155_R, OMN_156_Y, OMN_157_B,
  OMN_158_B,
  OMN_145_R, OMN_148_R,
    OMN_068_R, OMN_069_Y, OMN_070_B,
    OMN_096, OMN_213_B,
    OMN_000_B, OMN_034_Y, OMN_038_B, OMN_039, OMN_040_B, OMN_047, OMN_048, OMN_248, OMN_249,
    OMN_115_R, OMN_116_Y, OMN_117_B, OMN_140, OMN_199_B,
  OMN_147_Y,
    OMN_137_R, OMN_138_Y, OMN_139_B, OMN_193_R, OMN_194_Y, OMN_195_B,
    OMN_196_R, OMN_197_Y, OMN_198_B,
    OMN_103_R, OMN_104_Y, OMN_105_B,
  OMN_109_R, OMN_110_Y, OMN_111_B, OMN_118_R, OMN_119_Y, OMN_120_B,
  OMN_166_R, OMN_167_Y, OMN_168_B, OMN_178_R, OMN_179_Y, OMN_180_B, OMN_181_R, OMN_182_Y, OMN_183_B,
    OMN_100_R, OMN_101_Y, OMN_102_B, OMN_160_R, OMN_161_Y, OMN_162_B, OMN_175_R, OMN_176_Y, OMN_177_B,
    OMN_097,
    OMN_080_R, OMN_081_Y, OMN_082_B,
    OMN_015_R, OMN_016_Y, OMN_017_B, OMN_077_R, OMN_078_Y, OMN_079_B,
    OMN_121_R, OMN_122_Y, OMN_123_B,
    OMN_219_R, OMN_220_Y, OMN_221_B, OMN_033_Y, OMN_035_Y, OMN_004_R, OMN_007_R, OMN_008_R, OMN_009_R, OMN_010_Y, OMN_011_B,
    OMN_018_R, OMN_019_Y, OMN_020_B, OMN_021_R, OMN_022_Y, OMN_023_B,
    OMN_024_R, OMN_025_Y, OMN_026_B, OMN_044_R, OMN_045_Y, OMN_046_B,
    OMN_056_R, OMN_057_Y, OMN_058_B, OMN_163_R, OMN_164_Y, OMN_165_B, OMN_106_R, OMN_107_Y, OMN_108_B, OMN_133_B, OMN_187_R, OMN_188_Y, OMN_189_B, OMN_203, OMN_209, OMN_210, OMN_211, OMN_212, OMN_230]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.OMN

end
