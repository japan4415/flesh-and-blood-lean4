module

public import FabCards.MPG.Meta
public import FabCards.HVY

@[expose] public section

namespace FabCards.MPG

open Fab FabCards.MPG.Meta

/-- Jarl's Ice plays place Frostbite in an opposing exposed armor slot. -/
def MPG_000 : CardDef := { WTR.draftCard MPG_000_meta [
  .triggered (.onPlayCard { supertypes := [.talent .ice] }) false none none {
    body := .prim (.equipmentOperation (.createFrostbiteAt .chooseOpposing)) } ] with status := .full }

/-- Seismic Eruption creates three Seismic Surges at instant speed. -/
def MPG_024_Y : CardDef := { WTR.draftCard MPG_024_Y_meta [] (some {
  body := .prim (.createToken .controller WTR.WTR_075.id 3) }) with status := .full }

/-- Test of Iron Grip makes the losing hero discard after a decided Clash. -/
def MPG_025_R : CardDef :=
  { HVY.defendAndClash MPG_025_R_meta .loserDiscards with status := .full }

/-- Clash of Bravado lets the winner destroy one Aura controlled by the other hero. -/
def MPG_015_Y : CardDef :=
  { HVY.defendAndClash MPG_015_Y_meta .destroyLosersAura with status := .full }

/-- Pec Perfect clashes once for every defending card, with the loser's top card at stake. -/
def MPG_017_R : CardDef :=
  { WTR.draftCard MPG_017_R_meta [.triggered .onEachDefendingCard false none none {
      body := .prim (.clash .defendingHero .destroyLosersDeckTop) }] with status := .full }

/-- Daily Grind grants defending attack actions a clash and destroys itself at the start of turn. -/
def MPG_022_B : CardDef :=
  { WTR.draftCard MPG_022_B_meta [
      .static_ none (.allMatching .controller CardFilter.attackAction)
        (.grantTrigger .onDefend none (.prim (.clash .attackingHero .destroyLosersDeckTop))),
      .triggered .onStartOfTurn false none none { body := .prim (.destroy .self_) } ] with status := .full }

/-- Only a Guardian attack triggers Clash of Mountains. -/
def clashOfMountains (base : CardDef) : CardDef :=
  HVY.defendAndClash base (.winnerToken WTR.WTR_075.id) (.onDefendAttack (.attackSupertype (.class_ .guardian)))

/-- Clash of Mountains, red. -/
def MPG_061_R : CardDef := { clashOfMountains MPG_061_R_meta with status := .full }

/-- Clash of Mountains, yellow. -/
def MPG_062_Y : CardDef := { clashOfMountains MPG_062_Y_meta with status := .full }

/-- Clash of Mountains, blue. -/
def MPG_063_B : CardDef := { clashOfMountains MPG_063_B_meta with status := .full }

/-- Hostile Encroachment gives the attacked hero a draw and a discard on Crush. -/
def MPG_033_R : CardDef := { WTR.draftCard MPG_033_R_meta [
    .triggered .onAttackHero false none none { body := .prim (.draw .defendingHero (.const 1)) },
    .triggered .onCrush false none none { body := .prim (.discardChoice .defendingHero .any (.const 1)) }]
  with status := .full }

/-- Little Big Foot compares the controller's own pitched cards against the printed threshold. -/
def littleBigFoot (base : CardDef) (power : Int) : CardDef :=
  WTR.draftCard base [.static_ (some (.zoneCountGe .controller .pitch { minCost := some 3 } 2))
    .self_ (.addPower (.const power))]

/-- Little Big Foot, red. -/
def MPG_038_R : CardDef := { littleBigFoot MPG_038_R_meta 6 with status := .full }

/-- Little Big Foot, yellow. -/
def MPG_039_Y : CardDef := { littleBigFoot MPG_039_Y_meta 5 with status := .full }

/-- Little Big Foot, blue. -/
def MPG_040_B : CardDef := { littleBigFoot MPG_040_B_meta 4 with status := .full }

/-- Richter Scale sacrifices itself to create two Seismic Surge tokens. -/
def MPG_006 : CardDef :=
  { WTR.draftCard MPG_006_meta [.activated .action false { actionPoints := 1, resources := 0 }
    [{ cost := .destroySelf }] none false { body := .prim (.createToken .controller WTR.WTR_075.id 2) }] with status := .full }

/-- Tremor of Resistance gets two additional defense while its controller has a Seismic Surge. -/
def MPG_012 : CardDef :=
  { WTR.draftCard MPG_012_meta [
      WTR.tokenDefense (WTR.controlsNamedToken ["Seismic Surge"]) 2 ] with status := .full }

/-- The attacker chooses a Seismic Surge controlled by the hero that took Crush damage. -/
def flattenTheField (base : CardDef) : CardDef :=
  let filter : CardFilter := { types := [.token], nameIn := ["Seismic Surge"] }
  WTR.draftCard base [.triggered .onCrush false none none {
    body := .destroyPermanentChoice .controller filter false .nop .nop (some .defendingHero) }]

/-- Flatten the Field, red. -/
def MPG_076_R : CardDef := { flattenTheField MPG_076_R_meta with status := .full }

/-- Flatten the Field, yellow. -/
def MPG_077_Y : CardDef := { flattenTheField MPG_077_Y_meta with status := .full }

/-- Flatten the Field, blue. -/
def MPG_078_B : CardDef := { flattenTheField MPG_078_B_meta with status := .full }

/-- Destroy the damaged hero's top deck card on Crush. -/
def grindThemDown (base : CardDef) : CardDef :=
  WTR.draftCard base [.triggered .onCrush false none none {
    body := .destroyDeckTop .defendingHero .any .nop }]

/-- Grind Them Down, red. -/
def MPG_079_R : CardDef := { grindThemDown MPG_079_R_meta with status := .full }

/-- Grind Them Down, yellow. -/
def MPG_080_Y : CardDef := { grindThemDown MPG_080_Y_meta with status := .full }

/-- Grind Them Down, blue. -/
def MPG_081_B : CardDef := { grindThemDown MPG_081_B_meta with status := .full }

/-- Rubble Raiser, red, uses the standard hidden Heave ability. -/
def MPG_082_R : CardDef := { MPG_082_R_meta with status := .full }

/-- Rubble Raiser, yellow. -/
def MPG_083_Y : CardDef := { MPG_083_Y_meta with status := .full }

/-- Rubble Raiser, blue. -/
def MPG_084_B : CardDef := { MPG_084_B_meta with status := .full }

/-- Strengthen the next Guardian attack action card in addition to the printed Heave. -/
def overswing (base : CardDef) (amount : Int) : CardDef :=
  let attack : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .guardian] }
  WTR.draftCard base [] (some { body := .grant (.nextCardPlayed attack) (.addPower (.const amount)) .thisTurn })

/-- Overswing, red. -/
def MPG_091_R : CardDef := { overswing MPG_091_R_meta 3 with status := .full }

/-- Overswing, yellow. -/
def MPG_092_Y : CardDef := { overswing MPG_092_Y_meta 2 with status := .full }

/-- Overswing, blue. -/
def MPG_093_B : CardDef := { overswing MPG_093_B_meta 1 with status := .full }

/-- Solid Ground costs one fewer resource per Seismic Surge currently controlled. -/
def MPG_019_B : CardDef :=
  { WTR.draftCard MPG_019_B_meta [
      .static_ none .self_ (.modifyPlayCostPerPermanent WTR.WTR_075.id (-1)) ] with status := .full }

/-- Gauntlet of Boulderhold pays three resources and itself for the next Guardian attack action. -/
def MPG_007 : CardDef :=
  let guardian : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .guardian] }
  { WTR.draftCard MPG_007_meta [
      .activated .action false { actionPoints := 1, resources := 3 } [{ cost := .destroySelf }] none true {
        body := .grant (.nextCardPlayed guardian) (.addPower (.const 2)) .thisTurn } ]
    with status := .full }

/-- Valda, Seismic Impact observes the same draw and turn-start events as Valda Brightaxe. -/
def MPG_001 : CardDef := { EVR.valdaSeismicSurges MPG_001_meta with status := .full }

/-- Draw a Crowd draws for every hero, then prepares the next Guardian attack action next action phase. -/
def MPG_044_B : CardDef :=
  let guardian : CardFilter := { CardFilter.attackAction with supertypes := [.class_ .guardian] }
  { WTR.draftCard MPG_044_B_meta [
    .triggered .onEnterArena false none none { body := .prim (.drawForEachHero true) },
    .triggered .onStartOfActionPhase false none none { body := .seqL [
      .prim (.destroy .self_),
      .grant (.nextCardPlayed guardian) (.addPower (.const 3)) .thisTurn ] } ] with status := .full }

/-- Craterhoof prepares Dominate for the next Guardian attack action played from arsenal. -/
def MPG_008 : CardDef :=
  { WTR.draftCard MPG_008_meta [
    .activated .action false { resources := 3, actionPoints := 1 } [{ cost := .destroySelf }] none true {
      body := .grant (.nextAttackCardFromArsenal WTR.guardianAttackAction) (.grantKeyword .dominate) .thisTurn } ]
    with status := .full }

/-- Discard Fearless Confrontation to weaken the declared attack and deny it Dominate. -/
def MPG_128_B : CardDef :=
  { WTR.draftCard MPG_128_B_meta [
      .activated .instant false {} [{ cost := .discardSelf }] none false {
        targets := [{ kind := .attackOnChainOrQueue }]
        body := .seqL [
          .grant (.obj (.slot 0)) (.addPower (.const (-1))) .thisChainLink,
          .grant (.obj (.slot 0)) (.denyAttackKeyword .dominate) .thisCombatChain ] } ]
    with status := .full }

/-- A Guardian attack starts the Clash; the losing hero must penalize their equipped gear. -/
def equipmentClash (base : CardDef) (subtype : Subtype) : CardDef :=
  HVY.defendAndClash base (.loserEquipmentCounterOrLife subtype)
    (.onDefendAttack (.attackSupertype (.class_ .guardian)))

/-- Clash of Heads. -/
def MPG_047_Y : CardDef := { equipmentClash MPG_047_Y_meta .head with status := .full }
/-- Clash of Chests. -/
def MPG_048_Y : CardDef := { equipmentClash MPG_048_Y_meta .chest with status := .full }
/-- Clash of Arms. -/
def MPG_049_Y : CardDef := { equipmentClash MPG_049_Y_meta .arms with status := .full }
/-- Clash of Legs. -/
def MPG_050_Y : CardDef := { equipmentClash MPG_050_Y_meta .legs with status := .full }
/-- Clash of Shields. -/
def MPG_051_Y : CardDef := { equipmentClash MPG_051_Y_meta .offHand with status := .full }
/-- Aftershock remembers Seismic Surge control even if the earlier token left the arena. -/
def aftershock (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onAttack false none (some (.controlledTokenThisTurn WTR.WTR_075.id)) {
      body := .prim (.createToken .controller WTR.WTR_075.id 1) } ]

/-- Aftershock, red. -/
def MPG_035_R : CardDef := { aftershock MPG_035_R_meta with status := .full }
/-- Aftershock, yellow. -/
def MPG_036_Y : CardDef := { aftershock MPG_036_Y_meta with status := .full }
/-- Aftershock, blue. -/
def MPG_037_B : CardDef := { aftershock MPG_037_B_meta with status := .full }

/-- Crash and Bash can reveal a card with Crush from hand to earn a Seismic Surge. -/
def crashAndBash (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onDefend false none none {
      body := .prim (.revealHandSubset .controller 1 false
        (.optionalTokenFromMatchingCard { keywords := [.crush] } WTR.WTR_075.id)) } ]

/-- Crash and Bash, red. -/
def MPG_109_R : CardDef := { crashAndBash MPG_109_R_meta with status := .full }
/-- Crash and Bash, yellow. -/
def MPG_110_Y : CardDef := { crashAndBash MPG_110_Y_meta with status := .full }
/-- Crash and Bash, blue. -/
def MPG_111_B : CardDef := { crashAndBash MPG_111_B_meta with status := .full }

/-- The Sunkwater equipment draws and gains defense when it bottoms a face-up arsenal card. -/
def sunkwater (base : CardDef) : CardDef :=
  WTR.draftCard base [
    .triggered .onDefend false none none { body := .prim (.arsenalEffect (.bottomFaceUpForDefense 1)) } ]

/-- Sunkwater Lookout. -/
def MPG_114 : CardDef := { sunkwater MPG_114_meta with status := .full }
/-- Sunkwater Exoshell. -/
def MPG_115 : CardDef := { sunkwater MPG_115_meta with status := .full }
/-- Sunkwater Pincers. -/
def MPG_116 : CardDef := { sunkwater MPG_116_meta with status := .full }
/-- Sunkwater Scalers. -/
def MPG_117 : CardDef := { sunkwater MPG_117_meta with status := .full }

/-- Geyser makes a Seismic Surge at its controller's end phase while its energy lasts. -/
def geyserOfSeismicStirrings (base : CardDef) (energy : Nat) : CardDef :=
  let charged := { base with front := { base.front with entryCounters := [(.energy, energy)] } }
  WTR.draftCard charged [
    .triggered (.onCountersEmptied .energy) false none none { body := .prim (.destroy .self_) },
    .triggered .onStartOfEndPhase false none none { body := .seqL [
      .prim (.removeCounter .self_ .energy (.const 1)),
      .prim (.createToken .controller WTR.WTR_075.id 1) ] } ]

/-- Geyser of Seismic Stirrings, red. -/
def MPG_103_R : CardDef := { geyserOfSeismicStirrings MPG_103_R_meta 3 with status := .full }
/-- Geyser of Seismic Stirrings, yellow. -/
def MPG_104_Y : CardDef := { geyserOfSeismicStirrings MPG_104_Y_meta 2 with status := .full }
/-- Geyser of Seismic Stirrings, blue. -/
def MPG_105_B : CardDef := { geyserOfSeismicStirrings MPG_105_B_meta 1 with status := .full }
/-- Visit Anvilheim repairs one equipped Guardian off-hand using its paid X. -/
def MPG_021_B : CardDef := { WTR.draftCard MPG_021_B_meta [] (some {
  body := .prim (.choosePermanentCounterRemoval .controller .minusOneDefense
    { supertypes := [.class_ .guardian], types := [.equipment], subtypes := [.offHand] }
    none false .xValue true) }) with status := .full }

/-- Testament of Valahai gains two defense at three Seismic Surges and four at six. -/
def MPG_004 : CardDef :=
  let seismic : CardFilter := { types := [.token], nameIn := ["Seismic Surge"] }
  { WTR.draftCard MPG_004_meta [
      .static_ (some (.controlledPermanentCountGe seismic 3)) .self_ (.addDefense (.const 2)),
      .static_ (some (.controlledPermanentCountGe seismic 6)) .self_ (.addDefense (.const 2)) ]
    with status := .full }

/-- Put 'Em In Their Place makes the damaged hero redraw as many cards as they discarded. -/
def MPG_018_R : CardDef :=
  { WTR.draftCard MPG_018_R_meta [.triggered .onCrush false none none {
      body := .prim (.discardHand .defendingHero (some 0)) }]
    with status := .full }

/-- Leave a Dent gives the next Guardian attack a Crush trigger that destroys four top cards. -/
def MPG_020_B : CardDef :=
  let guardian : CardFilter := { supertypes := [.class_ .guardian] }
  let destroy := Effect.prim (.destroyCards .defendingHero (.deckTop 4))
  { WTR.draftCard MPG_020_B_meta [] (some {
      body := .grant (.nextAttack guardian) (.grantTrigger .onCrush none destroy) .thisTurn })
    with status := .full }

/-- Disenchantment of the Old Ones destroys every Aura controlled by the Guardian hero it Crushes. -/
def MPG_027_R : CardDef :=
  { WTR.draftCard MPG_027_R_meta [.triggered .onCrush false none
      (some (.activeDefenderSupertype (.class_ .guardian))) {
        body := .prim (.destroyCards .defendingHero (.permanents { subtypes := [.aura] })) }]
    with status := .full }

/-- Annexation of Grandeur takes control of one Aura controlled by the Guardian hero it Crushes. -/
def MPG_030_Y : CardDef :=
  { WTR.draftCard MPG_030_Y_meta [.triggered .onCrush false none
      (some (.activeDefenderSupertype (.class_ .guardian))) {
        body := .prim (.transferPermanent .defendingHero .controller { subtypes := [.aura] }) }]
    with status := .full }

/-- Knock 'Em Off Their Feet taps the hero who took Crush damage. -/
def BDD_008_R : CardDef :=
  { WTR.draftCard BDD_008_R_meta [.triggered .onCrush false none none {
      body := .prim (.tapHeroOrPermanent .defendingHero { types := [.hero] }) }] with status := .full }

/-- Smelting of the Old Ones destroys all equipment with -1 defense counters on the Guardian it Crushes. -/
def MPG_028_R : CardDef :=
  { WTR.draftCard MPG_028_R_meta [.triggered .onCrush false none
      (some (.activeDefenderSupertype (.class_ .guardian))) {
        body := .prim (.attackHitReward (.destroyEquipmentWithDefenseCounter .defendingHero true)) }]
    with status := .full }

/-- Fault Line gains power with an occupied arsenal and clears every arsenal when it crushes. -/
def MPG_032_R : CardDef :=
  { WTR.draftCard MPG_032_R_meta [
      .static_ (some (.not_ (.zoneEmpty .controller .arsenal))) .self_ (.addPower (.const 1)),
      .triggered .onCrush false none none {
        body := .prim (.arsenalEffect .bottomEachArsenal) } ] with status := .full }

/-- Renounce Grandeur gains power against aura tokens and denies their creation on the hit hero's next turn. -/
def MPG_034_R : CardDef :=
  { WTR.draftCard MPG_034_R_meta [
      .static_ (some (.defendingHeroControlsPermanent { types := [.token], subtypes := [.aura] }))
        .self_ (.addPower (.const 1)),
      .triggered .onCrush false none none {
        body := .grant (.player .defendingHero) (.cantCreateTokenSubtype .aura) .untilEndOfNextTurn } ]
    with status := .full }

/-- Hoarding of Denial counts expensive defenders on all open links while it is defending. -/
def MPG_009 : CardDef :=
  { WTR.draftCard MPG_009_meta [
      .static_ (some .sourceDefending) .self_ (.addDefense (.defendingCardsOnChain false { minCost := some 3 })) ]
    with status := .full }

/-- Seismic Shelter gives controlled defending attack actions defense per controlled Seismic Surge. -/
def MPG_023_B : CardDef :=
  { WTR.draftCard MPG_023_B_meta [
      .static_ none (.allMatching .controller .attackAction)
        (.addDefensePerControlledTokenWhileDefending "Seismic Surge"),
      .triggered .onStartOfTurn false none none { body := .prim (.destroy .self_) } ]
    with status := .full }

/-- Promising Terrain adds a Seismic Surge to each batch and checks the survivors after departure. -/
def MPG_045_B : CardDef :=
  let surge : CardFilter := { types := [.token], nameIn := ["Seismic Surge"] }
  { WTR.draftCard MPG_045_B_meta [
      .static_ none .self_ (.addTokenCreationMatching surge 1),
      .triggered .onStartOfActionPhase false none none {
        body := .seqL [.prim (.destroy .self_), .ifThen (.controlledPermanentCountGe surge 3)
          (.seqL [.prim (.draw .controller (.const 1)), .prim (.gainLife .controller (.const 1))]) .nop] } ]
    with status := .full }

/-- Ley Line creates a Seismic Surge on entry or after its controller deals damage. -/
def MPG_013_B : CardDef :=
  let surge : CardFilter := { types := [.token], nameIn := ["Seismic Surge"] }
  let create : EffectDef := { body := .prim (.createToken .controller WTR.WTR_075.id 1) }
  { WTR.draftCard MPG_013_B_meta [
      .triggered .onEnterArena false none none create,
      .triggered .onControllerDealsDamage false none none create,
      .triggered .onStartOfEndPhase false none none {
        body := .ifThen (.controlledPermanentCountGe surge 1) .nop (.prim (.destroy .self_)) } ]
    with status := .full }

/-- Headbutt compares currently equipped head cards and weakens the hit hero's equipped head on Crush. -/
def MPG_016_B : CardDef :=
  let head : CardFilter := { subtypes := [.head] }
  { WTR.draftCard MPG_016_B_meta [
      .static_ none .self_ (.forbidMatchingDefender { types := [.equipment], excludeSubtypes := [.head] }),
      .static_ none .self_ (.addPowerIfOnlyAttackerEquippedMatching head 1),
      .triggered .onCrush false none none {
        body := .prim (.destroyCards .defendingHero (.weakenEquipment 1 head true)) } ]
    with status := .full }

/-- Tectonic Instability cycles one arsenal per hero, then creates a Seismic Surge for each card drawn. -/
def MPG_046_B : CardDef :=
  { WTR.draftCard MPG_046_B_meta [] (some {
      body := .prim (.eachHeroMovesHeldCard (.bottomDeckThenDraw WTR.WTR_075.id) true) })
    with status := .full }

/-- Break Stature destroys an Aura token and prohibits the hit hero from creating Auras with its names. -/
def MPG_014_Y : CardDef :=
  { WTR.draftCard MPG_014_Y_meta [
      .triggered .onCrush false none none {
        body := .prim (.destroyCards .defendingHero .banDestroyedAuraNames) } ]
    with status := .full }

/-- Call for Backup lets an opponent choose which of two differently named graveyard cards to banish. -/
def MPG_126_R : CardDef :=
  { WTR.draftCard MPG_126_R_meta [
      .triggered .onDefend false none none { body := .chooseGraveyardSplit .attackAction } ]
    with status := .full }

/-- Blinding blanks cards owned by the hit Guardian during that hero's next turn. -/
def MPG_026_R : CardDef :=
  { WTR.draftCard MPG_026_R_meta [
      .triggered .onCrush false none (some (.activeDefenderSupertype (.class_ .guardian))) {
        body := .grant (.player .defendingHero) (.loseOwnedBaseProperty .printedAbilities) .untilEndOfNextTurn } ]
    with status := .partial }

/-- Annexation gives the attacker access to the hit Guardian's face-up arsenal through the attacker's next turn. -/
def MPG_029_Y : CardDef :=
  { WTR.draftCard MPG_029_Y_meta [
      .triggered .onCrush false none (some (.activeDefenderSupertype (.class_ .guardian))) {
        body := .grant (.player .defendingHero) .annexFaceUpArsenal .untilEndOfNextTurn } ]
    with status := .partial }

/-- Annexation of the Forge equips existing equipment from the Guardian hero hit by Crush. -/
def MPG_031_Y : CardDef :=
  { WTR.draftCard MPG_031_Y_meta [
      .triggered .onCrush false none (some (.activeDefenderSupertype (.class_ .guardian))) {
        body := .prim (.equipmentOperation (.takeEquippedEquipment .defendingHero)) } ]
    with status := .full }

/-- Tremor increases every token batch this turn, including its own Gold. -/
def SMP_032 : CardDef :=
  { WTR.draftCard SMP_032_meta [] (some { body := .seqL [
    .grant .allHeroes (.addTokenCreationMatching .any 1) .thisTurn,
    .prim (.createToken .controller ⟨"DYN_243"⟩ 1) ] }) with status := .partial }

/-- Bolfar fights unarmed and prepares one optional extra hero for the next Crush attack action. -/
def SMP_001 : CardDef :=
  { WTR.draftCard SMP_001_meta [
    .static_ none .self_ .forbidWeaponEquip,
    .activated .action false { actionPoints := 1, resources := 3 } [] none true {
      body := .grant (.nextCardPlayed .attackAction) .mayAttackAdditionalHero .thisTurn } ] with status := .full }

/-- Bravo turns an arsenal card face up and buffs that exact card if it has Crush. -/
def BDD_001 : CardDef :=
  let crush : CardFilter := { keywords := [.crush] }
  { WTR.draftCard BDD_001_meta [
    .activated .action false { actionPoints := 1, resources := 2 } [{ cost := .tapSource }] none true {
      body := .prim (.chooseArsenalToTurnFaceUp .controller false
        (bonus := some (crush, [.power 2, .keyword .dominate]))) } ] with status := .full }

/-- The Base banishes chosen hand actions before adding them to its link and counts the defending actions. -/
def MPG_113 : CardDef :=
  let action : CardFilter := { types := [.action] }
  { WTR.draftCard MPG_113_meta [
    .static_ none .self_ (.defineDefense .defendingActionsOnActiveLink),
    .triggered .onDefend false none none {
      body := .prim (.chooseDefendingCardMove .banishFromHandThenJoin action) } ] with status := .full }

/-- Groundbreaker Crix grows against Seismic Surge owners and clashes when attacking a Guardian. -/
def SMP_004 : CardDef :=
  let surge : CardFilter := { types := [.token], nameIn := ["Seismic Surge"] }
  { WTR.draftCard SMP_004_meta [
      .static_ (some (.defendingHeroControlsPermanent surge)) (.allAttacks .any) (.addPower (.const 1)),
      .triggered .onControlledAttackAgainstHero false none (some (.activeDefenderSupertype (.class_ .guardian))) {
        body := .prim (.clash .defendingHero (.winnerToken WTR.WTR_075.id)) } ] with status := .full }

/-- Reya's owned Blocks and controlled equipment can protect a hero and earn Gold. -/
def SMP_005 : CardDef :=
  { WTR.draftCard SMP_005_meta [
      .static_ none (.allOwnedMatchingCards .controller { types := [.block] }) (.grantKeyword .protect),
      .static_ none .self_ (.giveEquipmentKeywordAtDefense .protect 1),
      .triggered .onProtectAnotherHero false none none {
        body := .prim (.createToken .controller DYN.DYN_243.id 1) } ] with status := .full }

/-- Victor fixes an opponent's next Clash and can spend three Gold to strengthen an attack. -/
def SMP_006 : CardDef :=
  { WTR.draftCard SMP_006_meta [
      .activated .instant false {} [{ cost := .tapSource }] none false {
        body := .prim (.heroGroup (.chooseClashRevealBonus 1 DYN.DYN_243.id)) },
      .triggered .onControlledAttack false none none {
        body := .mayDestroyPermanentsToPay .controller .gold 3 (.seqL [
          .grant (.obj .currentAttack) (.addPower (.const 3)) .thisChainLink,
          .grant (.obj .currentAttack) (.grantKeyword .dominate) .thisChainLink ]) } ] with status := .full }

/-- Kox can pay Gold to reorder the shared event deck without publicly revealing it. -/
def SMP_003 : CardDef :=
  { WTR.draftCard SMP_003_meta [
      .activated .action false { actionPoints := 1 }
        [{ cost := .tapSource }, { cost := .destroyPermanent .gold 1 }] none true {
          body := .prim (.heroGroup (.lookAndOrderPalaceDeck 3)) } ] with status := .full }

/-- Air of a Comeback recovers an action, or permits one from an empty-handed hero's graveyard. -/
def SMP_007 : CardDef :=
  let nonAttack : CardFilter := { types := [.action], excludeSubtypes := [.attack] }
  let recovery := Effect.ifThen (.zoneEmpty .controller .hand)
    (.prim (.prepareGraveyardPlay (.optionallyPlayWithoutBaseResources nonAttack)))
    (.prim (.putGraveyardCardOnDeck .controller nonAttack false true))
  { WTR.draftCard SMP_007_meta [] (some { body := recovery }) with status := .full }

/-- The next attack gains power equal to the Gold its controller has when its trigger resolves. -/
def SMP_008 : CardDef :=
  { WTR.draftCard SMP_008_meta [] (some { body := .seqL [
      .prim (.createToken .controller DYN.DYN_243.id 1),
      .grant (.nextAttack .any) (.grantTrigger .onAttack none
        (.grant .self_ (.addPower .controlledGold) .thisChainLink)) .thisTurn ] }) with status := .full }

/-- Every final winner draws after the turn player clashes clockwise around the table. -/
def SMP_009 : CardDef :=
  { WTR.draftCard SMP_009_meta [] (some { body := .seqL [
      .grant (.player .controller) (.drawOnEachClashWin SMP_009_meta.id) .thisTurn,
      .prim (.heroGroup .clashWithEachOpposingHero) ] }) with status := .full }

/-- This turn's lethal damage earns another turn and ignores ordinary hero attack range. -/
def SMP_010 : CardDef :=
  { WTR.draftCard SMP_010_meta [] (some {
      body := .grant (.player .controller) (.extraTurnOnLethalDamage SMP_010_meta.id) .thisTurn })
    with status := .full }

/-- The jackpot includes the Gold created by the first instruction. -/
def SMP_011 : CardDef :=
  { WTR.draftCard SMP_011_meta [] (some { body := .seqL [
      .prim (.createToken .controller DYN.DYN_243.id 1), .prim (.draw .controller .controlledGold) ] })
    with status := .full }

/-- Lion's Pounce brings every living hero into one shared three-power attack. -/
def SMP_028 : CardDef :=
  { WTR.draftCard SMP_028_meta [] (some { palaceAttackAllHeroes := true }) with status := .full }

/-- The life comparison is fixed before any higher-life hero discards. -/
def SMP_022 : CardDef :=
  { WTR.draftCard SMP_022_meta [] (some { body := .prim (.heroGroup .discardAtHigherLife) }) with status := .full }

/-- The next attack, including a weapon or ally attack, gains Dominate. -/
def SMP_023 : CardDef :=
  let grant : Effect := .grant (.nextAttack .any) (.grantKeyword .dominate) .thisTurn
  { WTR.draftCard SMP_023_meta [] (some { body := grant }) with status := .full }

/-- Each hero attacked before the end of this turn wagers for two Gold. -/
def SMP_024 : CardDef :=
  let prize := WagerPrize.tokens (List.replicate 2 DYN.DYN_243.id)
  let base := { SMP_024_meta with front := { SMP_024_meta.front with name := "Ezy Sqeez Bookie Syndicate" } }
  let grant : Effect := .grant (.player .controller) (.wagerOnHeroAttacks base.id prize) .thisTurn
  { WTR.draftCard base [] (some { body := grant }) with status := .full }

/-- The chosen opponent and the event controller each get one Gold. -/
def SMP_025 : CardDef :=
  { WTR.draftCard SMP_025_meta [] (some {
      body := .prim (.createTokenForChosenOpponent DYN.DYN_243.id true) }) with status := .full }

/-- At the beginning of this turn's end phase, penalize an active player with no hero hits. -/
def SMP_026 : CardDef :=
  { WTR.draftCard SMP_026_meta [] (some {
      body := .onPlayerEndPhase .controller
        (.ifThen .controllerHitHeroThisTurn .nop (.prim (.loseLife .controller (.const 2)))) })
    with status := .full }

/-- Give the chosen opponent a draw and weaken only their attacks that target this hero. -/
def SMP_027 : CardDef :=
  { WTR.draftCard SMP_027_meta [] (some { body := .seqL [
      .destroyPermanentChoice .controller { goldObject := true } false .nop .nop,
      .prim (.heroGroup (.chooseOpponentDrawAndPower (-2))) ] }) with status := .full }

/-- Recover an attack action to hand when any opposing hero has more life. -/
def SMP_029 : CardDef :=
  let recover : Effect := .ifThen .lessLifeThanOpponent
    (.prim (.recoverGraveyardCard .attackAction false))
    (.prim (.putGraveyardCardOnDeck .controller .attackAction false false))
  { WTR.draftCard SMP_029_meta [] (some { body := recover }) with status := .full }

/-- Draw an additional card when at least one opponent has more life. -/
def SMP_030 : CardDef :=
  let draw : Effect := .ifThen .lessLifeThanOpponent
    (.prim (.draw .controller (.const 2))) (.prim (.draw .controller (.const 1)))
  { WTR.draftCard SMP_030_meta [] (some { body := draw }) with status := .full }

/-- Each hero completes their own hand or arsenal exchange before the next chooses. -/
def SMP_031 : CardDef :=
  { WTR.draftCard SMP_031_meta [] (some { body := .prim (.heroGroup .exchangeHeldForDraw) }) with status := .full }

/-- Random Events Unfold recycles itself before putting the new top event on the stack. -/
def SMP_012 : CardDef :=
  { WTR.draftCard SMP_012_meta [] (some {
      body := .prim (.heroGroup .shuffleAndFlipPalaceEvent) }) with status := .full }

/-- Each attack on a hero puts Gold on both sides, then wagers the opponent's Gold tokens. -/
def SMP_013 : CardDef :=
  let grant : Effect := .grant (.player .controller)
    (.wagerOnHeroAttacks SMP_013_meta.id .takeAllGold true) .thisTurn
  { WTR.draftCard SMP_013_meta [] (some { body := grant }) with status := .full }

/-- Assign the common optional equip effect to a Bloodied event card. -/
def bloodiedEvent (base : CardDef) (abilities : List Ability := []) : CardDef :=
  WTR.draftCard base abilities (some { body := .prim (.heroGroup .equipPalaceEvent) })

/-- Bloodied Helm trades one arsenal card for a draw after it is destroyed. -/
def SMP_014 : CardDef :=
  { bloodiedEvent SMP_014_meta [.activated .instant false {} [{ cost := .destroySelf }] none false {
    body := .prim (.privateCardMove .cycleArsenalMandatory) }] with status := .full }

/-- Bloodied Strapping discounts the next attack action card played this turn. -/
def SMP_015 : CardDef :=
  { bloodiedEvent SMP_015_meta [.activated .action false { actionPoints := 1 }
    [{ cost := .destroySelf }] none true {
      body := .grant (.nextCardPlayed .attackAction) (.modifyCost (-2)) .thisTurn }] with status := .full }

/-- Bloodied Gauntlet grants power to the next attack action card played this turn. -/
def SMP_016 : CardDef :=
  { bloodiedEvent SMP_016_meta [.activated .action false { actionPoints := 1 }
    [{ cost := .destroySelf }] none true {
      body := .grant (.nextCardPlayed .attackAction) (.addPower (.const 2)) .thisTurn }] with status := .full }

/-- Bloodied Boots is an action that grants two action points after its destruction. -/
def SMP_017 : CardDef :=
  { bloodiedEvent SMP_017_meta [.activated .action false { actionPoints := 1 }
    [{ cost := .destroySelf }] none false { body := .prim (.gainAP .controller (.const 2)) }] with status := .full }

/-- Bloodied Shield occupies an available off-hand slot and breaks when used to defend. -/
def SMP_018 : CardDef :=
  let shield := { SMP_018_meta with front := { SMP_018_meta.front with keywords := [.bladeBreak] } }
  { bloodiedEvent shield with status := .full }

/-- Arena Medic gains three life with an empty hand, and one life otherwise. -/
def SMP_019 : CardDef :=
  { WTR.draftCard SMP_019_meta [] (some {
      body := .ifThen (.zoneEmpty .controller .hand)
        (.prim (.gainLife .controller (.const 3))) (.prim (.gainLife .controller (.const 1))) })
    with status := .full }

/-- The next attack gains power and can reach any opposing hero in Smash Palace. -/
def SMP_020 : CardDef :=
  { WTR.draftCard SMP_020_meta [] (some { body := .seqL [
      .grant (.nextAttack .any) (.addPower (.const 1)) .thisTurn,
      .grant (.nextAttack .any) .attackAnyOpposingHero .thisTurn ] }) with status := .full }

/-- Crushing Impact replaces the next damage event of one to three with four.
Controller-chosen ordering against competing standard modifiers remains pending. -/
def SMP_021 : CardDef :=
  { WTR.draftCard SMP_021_meta [] (some {
      body := .prim (.heroGroup (.raiseNextDamageTo 4)) }) with status := .«partial» }

/-- Captain of the Guard improves the defense of cards with higher power than their attacks. -/
def MPG_127_B : CardDef :=
  { WTR.draftCard MPG_127_B_meta [
      .static_ none .self_ .improveDefendersWithPowerAboveAttack ] with status := .partial }

/-- Logical cards introduced with Mastery Pack Guardian and Smash Palace. -/
def mpgCards : List CardDef :=
  let overrides := [SMP_028, SMP_032,
  SMP_001, SMP_003, SMP_004, SMP_005, SMP_006, SMP_007, SMP_008, SMP_009, SMP_010, SMP_011,
  SMP_012, SMP_013, SMP_014, SMP_015, SMP_016, SMP_017, SMP_018, SMP_019, SMP_020, SMP_021,
  SMP_022, SMP_023, SMP_024, SMP_025, SMP_026, SMP_027, SMP_029, SMP_030, SMP_031,
  BDD_001, MPG_113, BDD_008_R, MPG_015_Y, MPG_017_R, MPG_022_B, MPG_028_R, MPG_032_R, MPG_034_R,
  MPG_004, MPG_018_R, MPG_020_B, MPG_027_R, MPG_030_Y,
  MPG_103_R, MPG_104_Y, MPG_105_B,
  MPG_021_B,
  MPG_047_Y, MPG_048_Y, MPG_049_Y, MPG_050_Y, MPG_051_Y,
  MPG_035_R, MPG_036_Y, MPG_037_B, MPG_109_R, MPG_110_Y, MPG_111_B,
  MPG_114, MPG_115, MPG_116, MPG_117, MPG_128_B,
  MPG_008,
  MPG_044_B,
  MPG_000, MPG_001, MPG_007,
  MPG_019_B,
  MPG_076_R, MPG_077_Y, MPG_078_B, MPG_079_R, MPG_080_Y, MPG_081_B,
  MPG_082_R, MPG_083_Y, MPG_084_B, MPG_091_R, MPG_092_Y, MPG_093_B,
  MPG_009, MPG_012, MPG_013_B, MPG_014_Y, MPG_016_B, MPG_023_B, MPG_029_Y, MPG_031_Y, MPG_045_B, MPG_046_B, MPG_126_R, MPG_127_B,
  MPG_006,MPG_038_R, MPG_039_Y, MPG_040_B, MPG_033_R, MPG_024_Y, MPG_025_R, MPG_026_R, MPG_061_R, MPG_062_Y, MPG_063_B]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.MPG

end
