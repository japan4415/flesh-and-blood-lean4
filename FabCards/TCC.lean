module

public import FabCards.TCC.Meta
public import FabCards.WTR
public import FabCards.DYN
public import FabCards.ARC
public import FabCards.CRU

@[expose] public section

namespace FabCards.TCC

open Fab FabCards.TCC.Meta

/-- Professor Teklovossen discounts Evo plays and gives his banished Evos a play permission. -/
def TCC_001 : CardDef :=
  let evos : CardFilter := { subtypes := [.evo] }
  { WTR.draftCard TCC_001_meta [
    .static_ none .self_ (.playMatchingFromBanished evos),
    .static_ none (.allMatching .controller evos) (.modifyCostPerOpposingHero (-1)) ]
    with status := .full }

/-- Teklo Blaster attacks once per turn for three resources. -/
def TCC_002 : CardDef := { WTR.draftCard TCC_002_meta [WTR.weaponAttackAbility 3] with status := .full }

/-- Proto Base Head provides the Base subtype. -/
def TCC_003 : CardDef := { TCC_003_meta with status := .full }

/-- Proto Base Chest provides the Base subtype. -/
def TCC_004 : CardDef := { TCC_004_meta with status := .full }

/-- Proto Base Arms provides the Base subtype. -/
def TCC_005 : CardDef := { TCC_005_meta with status := .full }

/-- Proto Base Legs provides the Base subtype. -/
def TCC_006 : CardDef := { TCC_006_meta with status := .full }

/-- Match the Teklo Blaster weapon by its current name. -/
def tekloBlaster : CardFilter :=
  { CardFilter.weaponAttack with types := [.weapon], nameIn := ["Teklo Blaster"] }

/-- Equip the corresponding Evo by transforming a Base and grant its printed modifier. -/
def tekloEvo (base : CardDef) (slot : EquipSlot) (scope : ModScope)
    (modifier : ContinuousMod) : CardDef :=
  WTR.draftCard base [.static_ none scope modifier] (some { body := .prim (.equipEvo slot) })

/-- Evo Tekloscope lets Teklo Blaster target distant opposing heroes. -/
def TCC_007_B : CardDef :=
  { tekloEvo TCC_007_B_meta .head (.allAttacks tekloBlaster) .attackAnyOpposingHero with status := .full }

/-- Evo Energy Matrix discounts Teklo Blaster's attack for every opposing hero. -/
def TCC_008_B : CardDef := { tekloEvo TCC_008_B_meta .chest (.allAttacks tekloBlaster)
    (.modifyCostPerOpposingHero (-1)) with status := .full }

/-- Evo Scatter Shot increases Teklo Blaster's power for every opposing hero. -/
def TCC_009_B : CardDef :=
  let weapon := { tekloBlaster with isWeaponAttack := false }
  { tekloEvo TCC_009_B_meta .arms (.allMatching .controller weapon) (.addPowerPerOpposingHero 1)
    with status := .full }

/-- Evo Rapid Fire gives the controller's Teklo Blaster attacks Go Again. -/
def TCC_010_B : CardDef :=
  { tekloEvo TCC_010_B_meta .legs (.allAttacks tekloBlaster) (.grantKeyword .goAgain) with status := .full }

/-- Apocalypse Automaton attacks up to one legal opposing hero per equipped Evo. -/
def TCC_011_R : CardDef :=
  let evos : CardFilter := { subtypes := [.evo] }
  { TCC_011_R_meta with status := .partial, front := { TCC_011_R_meta.front with
      playEffect := some { attackHeroLimitByEquipped := some evos } } }

/-- Red Under Loop uses Boost and returns itself to the deck on a hit. -/
def TCC_016_R : CardDef := { ARC.overLoop TCC_016_R_meta with status := .full }

/-- Red Bittering Thorns increases the next attack this turn if it hits. -/
def TCC_083_R : CardDef := { WTR.draftCard TCC_083_R_meta [.triggered .onHit false none none {
    body := .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn }] with status := .full }

/-- Growl strengthens the next Crouching Tiger on this combat chain. -/
def growl (base : CardDef) : CardDef :=
  let tiger := { CardFilter.attackAction with nameIn := ["Crouching Tiger"] }
  WTR.draftCard base [.triggered .onAttack false none none {
    body := .grant (.nextAttack tiger) (.addPower (.const 1)) .thisCombatChain }]

/-- Growl, red. -/
def TCC_086_R : CardDef := { growl TCC_086_R_meta with status := .full }

/-- Growl, yellow. -/
def TCC_094_Y : CardDef := { growl TCC_094_Y_meta with status := .full }

/-- A token is consumed at the start of its controller's turn before rewarding that player. -/
def startToken (base : CardDef) (reward : Effect) : CardDef :=
  WTR.draftCard base [.triggered .onStartOfTurn false none none {
    body := .seqL [.prim (.destroy .self_), reward] }]

/-- Might strengthens the controller's next attack. -/
def TCC_105 : CardDef := { startToken TCC_105_meta
    (.grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn) with status := .full }

/-- Vigor grants one resource point at the start of the controller's turn. -/
def TCC_107 : CardDef := { startToken TCC_107_meta
    (.prim (.gainResource .controller (.const 1))) with status := .full }

/-- The Bard's song affects the other heroes in clockwise order (CR 1.9.2c). -/
def song (base : CardDef) (effect : Prim) : CardDef :=
  WTR.draftCard base [] (some { body := .prim effect })

/-- Song of Jack-be-Quick gives every other hero a Quicken. -/
def TCC_064_B : CardDef :=
  { song TCC_064_B_meta (.createTokenForEachHero WTR.WTR_225.id false) with status := .full }

/-- Song of Sweet Nectar gives every other hero one life. -/
def TCC_065_B : CardDef := { song TCC_065_B_meta (.gainLifeForEachHero false) with status := .full }

/-- Song of the Rosen Matador gives every other hero a Vigor. -/
def TCC_066_B : CardDef :=
  { song TCC_066_B_meta (.createTokenForEachHero TCC_107.id false) with status := .full }

/-- Song of the Shining Knight gives every other hero a Might. -/
def TCC_067_B : CardDef :=
  { song TCC_067_B_meta (.createTokenForEachHero TCC_105.id false) with status := .full }

/-- Song of the Wandering Mind gives every other hero a draw. -/
def TCC_068_B : CardDef := { song TCC_068_B_meta (.drawForEachHero false) with status := .full }

/-- Song of Yesteryears has each other hero return one of their own attacks. -/
def TCC_069_B : CardDef :=
  { song TCC_069_B_meta (.bottomGraveyardCardForEachOtherHero .attackAction) with status := .full }

/-- Civic Peak's controller declares the other hero who will draw when the trigger resolves. -/
def TCC_030 : CardDef :=
  { WTR.draftCard TCC_030_meta [.triggered .onDefend false none none {
      targets := [{ kind := .opposingHero }]
      body := .prim (.draw (.ownerOfSlot 0) (.const 1)) }] with status := .full }

/-- This armor chooses another hero to receive the token during resolution. -/
def civicToken (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .prim (.createTokenForChosenOpponent token) }]

/-- Civic Duty creates a Vigor under another hero's control. -/
def TCC_031 : CardDef := { civicToken TCC_031_meta TCC_107.id with status := .full }

/-- Civic Guide creates a Might under another hero's control. -/
def TCC_032 : CardDef := { civicToken TCC_032_meta TCC_105.id with status := .full }

/-- Civic Steps creates a Quicken under another hero's control. -/
def TCC_033 : CardDef := { civicToken TCC_033_meta WTR.WTR_225.id with status := .full }

/-- Filters equipped Evo cards for Evo Upgrade effects (CR 8.4.11). -/
def equippedEvo : CardFilter := { subtypes := [.evo] }

/-- Mechanical Strength continuously gets one power for each equipped Evo. -/
def mechanicalStrength (base : CardDef) : CardDef :=
  WTR.draftCard base [.static_ none .self_ (.addPower (.equippedCount .controller equippedEvo))]

/-- Mechanical Strength, first printed in Round the Table in red. -/
def TCC_013_R : CardDef := { mechanicalStrength TCC_013_R_meta with status := .full }

/-- Mechanical Strength, first printed in Round the Table in blue. -/
def TCC_024_B : CardDef := { mechanicalStrength TCC_024_B_meta with status := .full }

/-- Boulder Drop's Crush makes the damaged hero put one hand card on top of their deck. -/
def boulderDrop (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onCrush false none none {
    body := .prim (.putHandOnDeck .defendingHero .top) }]

/-- Boulder Drop, yellow. -/
def TCC_039_Y : CardDef := { boulderDrop TCC_039_Y_meta with status := .full }

/-- Boulder Drop, blue. -/
def TCC_044_B : CardDef := { boulderDrop TCC_044_B_meta with status := .full }

/-- Pouncing Paws can be sacrificed at instant speed to create a playable Tiger. -/
def TCC_082 : CardDef :=
  { WTR.draftCard TCC_082_meta [.activated .instant false {} [{ cost := .destroySelf }] none false {
    body := DYN.createTiger 1 (.banished .thisTurn) }] with status := .full }

/-- A defending Tiger Eye Reflex creates a Tiger its owner can play next turn. -/
def tigerEyeReflex (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := DYN.createTiger 1 (.banished .nextTurn) }]

/-- Tiger Eye Reflex, yellow. -/
def TCC_098_Y : CardDef := { tigerEyeReflex TCC_098_Y_meta with status := .full }

/-- Tiger Eye Reflex, blue. -/
def TCC_102_B : CardDef := { tigerEyeReflex TCC_102_B_meta with status := .full }

/-- Sacrifice the aura at turn start and modify one subsequent Guardian attack card. -/
def guardianPrep (base : CardDef) (power : Nat) (discount : Bool) : CardDef :=
  let next := ModScope.nextCardPlayed WTR.guardianAttackAction
  let cheaper : List Effect := if discount then [.grant next (.modifyCost (-1)) .thisTurn] else []
  WTR.draftCard base [.triggered .onStartOfTurn false none none {
    body := .seqL ([.prim (.destroy .self_), .grant next (.addPower (.const power)) .thisTurn] ++ cheaper) }]

/-- Crash Down, red. -/
def TCC_037_R : CardDef :=
  { guardianPrep TCC_037_R_meta 6 false with status := .full }

/-- Crash Down, yellow. -/
def TCC_042_Y : CardDef :=
  { guardianPrep TCC_042_Y_meta 5 false with status := .full }

/-- Earthlore Empowerment, red. -/
def TCC_038_R : CardDef :=
  { guardianPrep TCC_038_R_meta 5 true with status := .full }

/-- Earthlore Empowerment, yellow. -/
def TCC_043_Y : CardDef :=
  { guardianPrep TCC_043_Y_meta 4 true with status := .full }

/-- Final Act adds twice the number of cards in pitch when its attack trigger resolves. -/
def TCC_057_R : CardDef :=
  { WTR.draftCard TCC_057_R_meta [.triggered .onAttack false none none {
    body := .grant .self_ (.addPower (.allPitchCardsTimes 2)) .thisChainLink }] with status := .full }

/-- Offer a defending player three resources for one defense per opposing hero. -/
def crowdControl (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onDefend false none none {
    body := .mayPayResources .controller 3
      (.grant .self_ (.addDefense .opposingHeroCount) .thisChainLink) }]

/-- Crowd Control, red. -/
def TCC_060_R : CardDef := { crowdControl TCC_060_R_meta with status := .full }

/-- Crowd Control, yellow. -/
def TCC_063_Y : CardDef := { crowdControl TCC_063_Y_meta with status := .full }

/-- Crowd Control, blue. -/
def TCC_076_B : CardDef := { crowdControl TCC_076_B_meta with status := .full }

/-- Firewall, red. -/
def TCC_019_R : CardDef :=
  { WTR.draftCard TCC_019_R_meta [.triggered .onDefend false none none {
      body := .prim (.revealDeckTopOrBottom .controller { subtypes := [.evo] }) }] with status := .full }

/-- Firewall, yellow. -/
def TCC_022_Y : CardDef :=
  { WTR.draftCard TCC_022_Y_meta [.triggered .onDefend false none none {
      body := .prim (.revealDeckTopOrBottom .controller { subtypes := [.evo] }) }] with status := .full }

/-- Firewall, blue. -/
def TCC_026_B : CardDef :=
  { WTR.draftCard TCC_026_B_meta [.triggered .onDefend false none none {
      body := .prim (.revealDeckTopOrBottom .controller { subtypes := [.evo] }) }] with status := .full }

/-- Liquid-Cooled Mayhem counts the actual equipped Evo objects when paying (CR 5.1.7). -/
def liquidCooledMayhem (base : CardDef) : CardDef :=
  let evo : CardFilter := { types := [.equipment], subtypes := [.evo] }
  WTR.draftCard base [.static_ none .self_ (.modifyPlayCostPerEquipped evo (-1))]

/-- Liquid-Cooled Mayhem, red. -/
def TCC_012_R : CardDef := { liquidCooledMayhem TCC_012_R_meta with status := .full }

/-- Liquid-Cooled Mayhem, blue. -/
def TCC_023_B : CardDef := { liquidCooledMayhem TCC_023_B_meta with status := .full }

/-- Nom de Plume sacrifices itself to draw a card for each hero. -/
def TCC_051 : CardDef :=
  { WTR.draftCard TCC_051_meta [
      .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
        none true { body := .prim .drawForEachHero }] with status := .full }

/-- Sacrifice an instrument to let each hero create its own token. -/
def sharedInstrument (base : CardDef) (token : CardId) : CardDef :=
  WTR.draftCard base [
    .activated .action false { actionPoints := 1 } [{ cost := .destroySelf }]
      none true { body := .prim (.eachHeroCreatesToken token) }]

/-- Heart-throb gives each hero a Vigor. -/
def TCC_052 : CardDef := { sharedInstrument TCC_052_meta TCC_107.id with status := .full }

/-- Fiddle-dee gives each hero a Might. -/
def TCC_053 : CardDef := { sharedInstrument TCC_053_meta TCC_105.id with status := .full }

/-- Quickstep gives each hero a Quicken. -/
def TCC_054 : CardDef := { sharedInstrument TCC_054_meta WTR.WTR_225.id with status := .full }

/-- Encore returns one Bard attack action card from the controller's graveyard. -/
def TCC_061_Y : CardDef :=
  let bardAttack : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .bard] }
  { WTR.draftCard TCC_061_Y_meta [] (some {
      body := .prim (.recoverGraveyardCard bardAttack false) }) with status := .full }

/-- Melody collects one Copper for each other remaining hero when a Song play trigger resolves. -/
def TCC_049 : CardDef :=
  { WTR.draftCard TCC_049_meta [.triggered (.onPlayCard { subtypes := [.song] }) false none none {
      body := .prim (.createTokenAmount .controller CRU.CRU_197.id .opposingHeroCount) }]
    with status := .full }

/-- Jinglewood lets the target create their chosen token, and breaks after hitting. -/
def TCC_050 : CardDef :=
  { WTR.draftCard TCC_050_meta [
      .activated .action true { actionPoints := 1, resources := 3 } [] none true {
        targets := [{ kind := .opposingHero }]
        body := .seqL [
          .prim (.chooseTokenToCreate (.ownerOfSlot 0) [TCC_105.id, WTR.WTR_225.id, TCC_107.id]),
          .prim (.createToken .controller CRU.CRU_197.id 1) ] },
      .activated .action false { actionPoints := 1 } [] none false { body := .prim .weaponAttack },
      .triggered .onHit false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Hammer of Havenhold's power continually depends on the controller's current pitch zone. -/
def TCC_028 : CardDef :=
  { WTR.draftCard TCC_028_meta [
      WTR.weaponAttackAbility 3,
      .static_ (some (.zoneCountGe .controller .pitch { nameIn := ["Chivalry"] } 1)) .self_ (.addPower (.const 1)) ]
    with status := .full }

/-- Brevant waives Chivalry's copy limit and rewards each protection of another hero. -/
def TCC_027 : CardDef :=
  { WTR.draftCard TCC_027_meta [
      .static_ none .self_ (.allowAdditionalDeckCopies "Chivalry"),
      .triggered .onProtectAnotherHero false none none { body := .prim (.createToken .controller TCC_105.id 1) } ]
    with status := .full }

/-- Bastion of Duty can Protect another hero and has Temper. -/
def TCC_029 : CardDef := { TCC_029_meta with status := .full }

/-- Chivalry can defend another hero using Protect. -/
def TCC_048_B : CardDef := { TCC_048_B_meta with status := .full }

/-- Blood Scent can be spent after its controller attacked with a Crouching Tiger this turn. -/
def TCC_080 : CardDef :=
  { WTR.draftCard TCC_080_meta [
      .activated .instant false {} [{ cost := .destroySelf }]
        (some (.attackedWithNameThisTurn "Crouching Tiger")) false {
          body := .prim (.gainResource .controller (.const 1)) } ]
    with status := .full }

/-- Interlude shields a hero chosen on resolution and rewards preventing damage to another hero. -/
def interlude (base : CardDef) (amount : Int) : CardDef :=
  WTR.draftCard base [] (some { body := .prim (.preventDamageOnce .controller (.const amount)
    (firstToken := some CRU.CRU_197.id) (chooseLivingHero := true)) })

/-- Interlude, red. -/
def TCC_058_R : CardDef := { interlude TCC_058_R_meta 3 with status := .full }
/-- Interlude, yellow. -/
def TCC_062_Y : CardDef := { interlude TCC_062_Y_meta 2 with status := .full }
/-- Interlude, blue. -/
def TCC_075_B : CardDef := { interlude TCC_075_B_meta 1 with status := .full }

/-- Draw a card by destroying the mask after its controller's third hit on this chain. -/
def TCC_079 : CardDef :=
  { WTR.draftCard TCC_079_meta [
      .activated .instant false {} [{ cost := .destroySelf }] (some (.chainHitsAtLeast 3)) false {
        body := .prim (.draw .controller (.const 1)) } ] with status := .full }

/-- At Tower power, Colossal Bearing destroys an equipment with low defense when it hits a hero. -/
def TCC_034_R : CardDef :=
  let equipment : CardFilter := { types := [.equipment], maxDefense := some 1 }
  { WTR.draftCard TCC_034_R_meta [.triggered (.onHitHeroAtPower 13) false none none {
      body := .destroyPermanentChoice .controller equipment false .nop .nop (some .defendingHero) }]
    with status := .full }

/-- Lay Down the Law weakens non-equipment defenders while its attack meets its Tower threshold. -/
def TCC_035_R : CardDef :=
  { WTR.draftCard TCC_035_R_meta [
      .static_ none .self_ (.modifyMatchingDefendersDefenseAtPower 13 { excludeTypes := [.equipment] } (-1)) ]
    with status := .full }

/-- At Tower power, Smack of Reality destroys every Aura token the hit hero controls. -/
def TCC_036_R : CardDef :=
  let auraTokens : CardFilter := { types := [.token], subtypes := [.aura] }
  { WTR.draftCard TCC_036_R_meta [.triggered (.onHitHeroAtPower 13) false none none {
      body := .prim (.destroyCards .defendingHero (.permanents auraTokens)) }]
    with status := .full }

/-- Mauling Qi deals simultaneous damage to opponents after a Crouching Tiger link. -/
def TCC_088_R : CardDef :=
  { WTR.draftCard TCC_088_R_meta [
      .triggered .onHit false none (some (.prevChainLinkNamed "Crouching Tiger")) {
        body := .damageOpposingHeroes .generic 1 } ]
    with status := .full }

/-- Card definitions with native behavior in the simulation database. -/
def overrides : List CardDef := [
  TCC_034_R, TCC_035_R, TCC_036_R, TCC_088_R,
  TCC_058_R, TCC_062_Y, TCC_075_B,
  TCC_079, TCC_080,
  TCC_028, TCC_049, TCC_050, TCC_052, TCC_053, TCC_054, TCC_061_Y,
  TCC_051,
  TCC_012_R, TCC_023_B,
  TCC_019_R, TCC_022_Y, TCC_026_B,
  TCC_037_R, TCC_042_Y, TCC_038_R, TCC_043_Y,
  TCC_027, TCC_029, TCC_048_B, TCC_030, TCC_031, TCC_032, TCC_033,
  TCC_013_R, TCC_024_B, TCC_039_Y, TCC_044_B,
  TCC_057_R, TCC_060_R, TCC_063_Y, TCC_076_B,
  TCC_064_B, TCC_065_B, TCC_066_B, TCC_067_B, TCC_068_B, TCC_069_B,
  TCC_001, TCC_002, TCC_003, TCC_004, TCC_005, TCC_006, TCC_007_B, TCC_008_B, TCC_009_B, TCC_010_B, TCC_011_R, TCC_016_R,
  TCC_082, TCC_098_Y, TCC_102_B, TCC_083_R, TCC_086_R, TCC_094_Y, TCC_105, TCC_107]

/-- Logical cards first printed in Round the Table. -/
def tccCards : List CardDef :=
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.TCC

end
