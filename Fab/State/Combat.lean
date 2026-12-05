module

public import Fab.State.Zone
public import Fab.State.Lki

/-!
# Combat Chain state

Models the Flesh and Blood Combat Chain and its 7 steps (CR 3.5, 7.0-7.7):
Layer (7.1) → Attack (7.2) → Defend (7.3) → Reaction (7.4) → Damage (7.5) →
Resolution (7.6) → Close (7.7).

Every `ChainLink` retains an immutable `attackLki : LkiSnapshot` so properties such as Go Again
and card name remain readable even if the attack card leaves the combat chain (CR 1.2.3, 3.5.4b)
or a previous weapon attack-proxy ceases to exist (CR 1.4.3).
-/

@[expose] public section

namespace Fab

/-- The seven sequential steps of a Flesh and Blood Combat Chain (CR 7.1-7.7). -/
inductive CombatStep where
  /-- Step 1: Attack layer sits on the stack before entering the combat chain (CR 7.1). -/
  | layer
  /-- Step 2: Attack enters the new chain link and becomes attacking (CR 7.2). -/
  | attack
  /-- Step 3: Defending hero declares defending cards from hand and/or equipment (CR 7.3). -/
  | defend
  /-- Step 4: Attack Reactions, Defense Reactions, and Instants on the stack (CR 7.4). -/
  | reaction
  /-- Step 5: Combat damage calculation `{p} - {d}` and Hit determination (CR 7.5). -/
  | damage
  /-- Step 6: Go Again +1 AP and opportunity to continue with a new chain link (CR 7.6). -/
  | resolution
  /-- Step 7: Equipment wear, arena return preserving `ObjId`, graveyard cleanup (CR 7.7). -/
  | close
deriving DecidableEq, Repr, Hashable

/-- Strictly next step in the 7-step Combat Chain progression (CR 7.1-7.7). -/
def CombatStep.next? : CombatStep → Option CombatStep
  | .layer => some .attack
  | .attack => some .defend
  | .defend => some .reaction
  | .reaction => some .damage
  | .damage => some .resolution
  | .resolution => some .close
  | .close => none

/-- Full ordered list of the 7 Combat Chain steps (CR 7.1-7.7). -/
def CombatStep.allSteps : List CombatStep :=
  [.layer, .attack, .defend, .reaction, .damage, .resolution, .close]

/-- A wager waiting for the damage outcome of one particular attack (CR 8.5.46). -/
structure PendingWager where
  /-- The exact attack whose outcome decides the wager. -/
  attack : ObjId
  /-- The attacking player who made the wager. -/
  controller : PlayerId
  /-- The player defending the attack. -/
  opposing : PlayerId
  /-- Source and its characteristics when the wager was established. -/
  source : ObjId
  /-- The source characteristics recorded when the wager was made. -/
  sourceLki : LkiSnapshot
  /-- The effect on the winning player. -/
  prize : WagerPrize
  /-- The attack must hit this wager's opposing hero to win. -/
  recipientSpecific : Bool := false
deriving DecidableEq, Repr

/-- Valid combat attack targets in Flesh and Blood (CR 7.1, 8.3.14). -/
inductive AttackTarget where
  /-- Opposing Hero. -/
  | hero (p : PlayerId)
  /-- Living Ally permanent with its own life total. -/
  | ally (id : ObjId)
  /-- Permanent with Spectra (destroying it and closing the chain). -/
  | spectra (id : ObjId)
deriving DecidableEq, Repr

/-- The physical recipient, if the chosen target is a permanent. -/
def AttackTarget.permanent? : AttackTarget → Option ObjId
  | .hero _ => none
  | .ally id | .spectra id => some id

/-- A single Chain Link on an open Combat Chain (CR 3.5.4). -/
structure ChainLink where
  /-- One-based link ordinal within this combat chain. -/
  linkId : LinkId
  /-- Attack power captured as the chain starts closing, before defenses leave. -/
  closingPower : Option Nat := none
  /-- One-based attack ordinal for the attacking player within the turn. -/
  turnAttackOrdinal : Nat := 0
  /-- Subtypes of this player's earlier attacks, captured only for an actual attack declaration. -/
  priorAttackSubtypes : Option (List (List Subtype)) := none
  /-- Supertypes already seen on this attacker's previous attacks this turn. -/
  priorAttackSupertypes : List Supertype := []
  /-- Attackers and keywords already seen on this turn's attacks before this link. -/
  priorAttackKeywords : List (PlayerId × KeywordInst) := []
  /-- Earlier attacks with this exact weapon during this turn. -/
  priorSourceWeaponAttacks : Nat := 0
  /-- Value of X declared when playing this attack action card. -/
  declaredX : Nat := 0
  /-- Attacking player. -/
  attacker : PlayerId
  /-- Defending hero's player. -/
  defender : PlayerId
  /-- Explicit attack target; a missing choice represents the sole defending hero. -/
  attackRecipient : Option AttackTarget := none
  /-- Further distinct recipients of this attack in addition to its primary target (CR 1.4.5c). -/
  additionalAttackRecipients : List AttackTarget := []
  /-- Attacking card or `attackProxy` `ObjId` currently on `Zone.combatChain`, if still present. -/
  attack : Option ObjId := none
  /-- Weapon or permanent attack source `ObjId` on `Zone.combatChain`, if this is a weapon attack (CR 1.4.3). -/
  attackSource : Option ObjId := none
  /-- Arena zone occupied by the source before it entered the chain (CR 7.7.5). -/
  attackSourceOrigin : Option Zone := none
  /-- Whether this exact attacking object was played from hand (CR 5.1). -/
  playedFromHand : Bool := false
  /-- Whether the attacking card was played from arsenal (CR 5.1, 7.2). -/
  playedFromArsenal : Bool := false
  /-- Whether the attack action card was played from banishment. -/
  playedFromBanished : Bool := false
  /-- Names registered for the attack action's own paid play this turn. -/
  playedAttackNames : List String := []
  /-- Conditional static Go Again at chain entry, used when the attack is absent (CR 3.5.4b). -/
  conditionalGoAgainAtEntry : Bool := false
  /-- The source's numeric restrictions captured for the closed or removed attack. -/
  fixedCombatValuesAtEntry : Bool := false
  /-- Immutable Last Known Information captured for this link's attack (CR 1.2.3, 3.5.4b). -/
  attackLki : LkiSnapshot
  /-- Face of the last card discarded to pay for this attack (CR 5.1.9). -/
  discardedForPlay : Option CardFace := none
  /-- Face of the card banished for this attack's Boost cost (CR 8.3.9). -/
  boostBanishedForPlay : List CardFace := []
  /-- Public card faces actually pitched to pay for this layer. -/
  pitchedForPlay : List CardFace := []
  /-- Faces of the cards banished to pay for this attack's effect-cost (CR 5.1.8). -/
  effectCostBanished : List CardFace := []
  /-- Public faces of cards banished by an effect sourced by this attack. -/
  sourcedBanishments : List (ObjId × CardFace) := []
  /-- The public faces of the cards charged to play this attack. -/
  chargedCards : List CardFace := []
  /-- Whether the optional additional cost of the attack was paid. -/
  additionalCostPaid : Bool := false
  /-- Number of Scrap costs actually paid for this play. -/
  cardsScrapped : Nat := 0
  /-- Talents publicly revealed for this attack's Fusion (CR 8.3.17d). -/
  fusedTalents : List Talent := []
  /-- Color of the card charged as an additional cost of this attack. -/
  chargedColor : Option ColorStrip := none
  /-- Temporary power `{p}` modifier granted to this chain link (Attack Reactions, Combo buffs). -/
  powerBonus : Int := 0
  /-- Sum of the positive adjustments recorded for this link's attack. -/
  powerGains : Nat := 0
  /-- Portion of the sum consisting of gains from the attack itself or Attack Reaction cards. -/
  ownOrReactionPowerGains : Nat := 0
  /-- Pending reductions of an incoming positive power gain on this link. -/
  pendingPowerGainReductions : List Nat := []
  /-- Applied reductions that follow their original continuous effect on this attack. -/
  appliedContinuousPowerReductions : List (ContinuousPowerGainKey × Nat) := []
  /-- Hold uncommitted gains out of combat power while their order is being chosen. -/
  deferredContinuousPowerGains : List (ContinuousPowerGainKey × Nat) := []
  /-- Source, defender limit, power, and restriction of each conditional power effect. -/
  powerForFewerDefenders : List (ContinuousPowerGainKey × Nat × Int × Bool) := []
  /-- Temporary defense `{d}` modifier granted to this chain link. -/
  defenseBonus : Int := 0
  /-- Factor applied to this link's damage to the defending hero before prevention. -/
  damageMultiplier : Nat := 1
  /-- A resolved ability made damage from this attack unpreventable (CR 6.4.10h). -/
  preventionForbidden : Bool := false
  /-- The link can hit and deal damage without producing hit triggered layers. -/
  hitTriggersSuppressed : Bool := false
  /-- Keywords dynamically granted to this link's attack (e.g., Go Again, Dominate). -/
  grantedKeywords : List KeywordInst := []
  /-- Triggered abilities granted to this attack for this chain link. -/
  grantedAbilities : List Ability := []
  /-- Conditional power modifiers and whether their original sources are restricted by Snag. -/
  grantedPowerAbilities : List (Ability × Bool) := []
  /-- The effect identity of each granted conditional power ability on this link. -/
  grantedPowerAbilityOrigins : List ContinuousPowerGainKey := []
  /-- Defending card and equipment `ObjId`s on `Zone.combatChain` defending this link. -/
  defending : List ObjId := []
  /-- Target defended by each card when an attack has multiple recipients (CR 7.0.5d). -/
  defendingFor : List (ObjId × AttackTarget) := []
  /-- Defenders added by an effect before ordinary defense is declared. -/
  earlierDefenders : List ObjId := []
  /-- A restriction on hand defense at the start of the declaration, before any card becomes defending. -/
  handDefenseForbiddenAtDeclaration : Bool := false
  /-- Number of cards that have defended from hand on this link, for Reprise (CR 8.3.8). -/
  defendedFromHandCount : Nat := 0
  /-- Cards still defending on this link that came from hand, for Dominate (CR 8.3.4). -/
  defendingFromHand : List ObjId := []
  /-- Equipped defenders keep their original slot while they are on the combat chain. -/
  defendingEquipmentOrigins : List (ObjId × Zone) := []
  /-- Number of action cards defending on this link for Overpower (CR 8.3.26). -/
  defendedActionCount : Nat := 0
  /-- Whether this link's attack hit during the Damage Step (CR 7.5.3). -/
  hit : Bool := false
  /-- The damage each recipient of a multi-target attack was actually dealt. -/
  targetDamage : List (AttackTarget × Nat) := []
  /-- Daggers that hit a hero due to another effect while this link was active. -/
  flickedDaggerHits : List ObjId := []
  /-- Amount of physical damage dealt by this link during the Damage Step (CR 7.5.2). -/
  damageDealt : Nat := 0
  /-- Subtypes of the weapon that dealt this link's damage, captured at the hit. -/
  hitWeaponSubtypes : List Subtype := []
  /-- Whether Go Again +1 AP has already been granted during Resolution Step (CR 7.6.2). -/
  goAgainGranted : Bool := false
  /-- An effect prevents this exact attack from having Go Again, even after its object leaves the link. -/
  goAgainForbidden : Bool := false
  /-- Whether this attack had unconditional printed Go Again before additional grants. -/
  printedGoAgainAtEntry : Bool := false
  /-- The attack card was the first Watery Grave card played from the graveyard this turn. -/
  firstWateryGravePlay : Bool := false
  /-- The attacker successfully played or activated an attack reaction on this link. -/
  attackReactionUsed : Bool := false
  /-- Total attack-reaction cards and abilities actually paid for on this link. -/
  attackReactionCount : Nat := 0
  /-- Players who have paid to play a reaction card on this link. -/
  reactionCardPlayers : List PlayerId := []
  /-- Players who paid for an instant card while this chain link was active. -/
  instantCardPlayers : List PlayerId := []
  /-- Players who played a card or activated an ability during this link's Reaction Step. -/
  reactionStepAnnouncements : List PlayerId := []
  /-- Supertypes of cards played by each player during this exact link. -/
  playedCardSupertypes : List (PlayerId × Supertype) := []
  /-- Wagers pending for the damage step of this link. -/
  pendingWagers : List PendingWager := []
  /-- Exact attacks that have wagered on this link, retained after the prizes are awarded. -/
  wageredAttacks : List ObjId := []
  /-- Whether this attack card was played using Rune Gate (CR 8.3.27a). -/
  runeGated : Bool := false
deriving DecidableEq, Repr

/-- The effective deduction for both settled and still-proposed power gains. -/
def ChainLink.continuousPowerReductions (link : ChainLink) : List (ContinuousPowerGainKey × Nat) :=
  let applied := link.appliedContinuousPowerReductions
  let deferred := link.deferredContinuousPowerGains
  applied.map (fun (key, amount) => (key, amount + (deferred.lookup key).getD 0)) ++
    deferred.filter (fun (key, _) => (applied.lookup key).isNone)

/-- The attacking card is the attack-source when the active attack is a proxy (CR 7.2.2b). -/
def ChainLink.attackingCard? (link : ChainLink) : Option ObjId :=
  link.attack.bind fun id => link.attackSource.or (some id)

/-- Whether the link has a hit from its attack or an independent dagger effect. -/
def ChainLink.didHit (link : ChainLink) : Bool := link.hit || !link.flickedDaggerHits.isEmpty

/-- Whether a shared event, and no hero, is making this attack. -/
def ChainLink.isPalaceEventAttack (link : ChainLink) : Bool :=
  link.attackLki.types.contains .event

/-- Whether the target on this link is its defending hero. -/
def ChainLink.targetsHero (link : ChainLink) : Bool :=
  match link.attackRecipient with
  | none | some (.hero _) => true
  | _ => false

/-- Every declared target of this attack, in declaration order. -/
def ChainLink.primaryAttackRecipient (link : ChainLink) : AttackTarget :=
  link.attackRecipient.getD (.hero link.defender)

/-- All attack targets, with the current recipient first. -/
def ChainLink.attackRecipients (link : ChainLink) : List AttackTarget :=
  link.primaryAttackRecipient :: link.additionalAttackRecipients

/-- Focus the same attack on one recipient without changing any combat values. -/
def ChainLink.focusAttackRecipient (link : ChainLink) (recipient : AttackTarget) (controller : PlayerId) :
    ChainLink :=
  { link with attackRecipient := some recipient, defender := controller
              additionalAttackRecipients := link.attackRecipients.filter (· != recipient) }

/-- Public defending cards assigned to one recipient of the attack. -/
def ChainLink.defendersAgainst (link : ChainLink) (recipient : AttackTarget) : List ObjId :=
  if link.additionalAttackRecipients.isEmpty then link.defending
  else link.defending.filter fun defender =>
    link.defendingFor.any fun entry => entry.1 == defender && entry.2 == recipient

/-- Heroes directly targeted by the same attack. -/
def ChainLink.attackedHeroes (link : ChainLink) : List PlayerId :=
  link.attackRecipients.filterMap fun | .hero hero => some hero | _ => none

/-- Record a defending card and its origin (CR 7.3.2, 7.4.2). -/
def ChainLink.addDefender (link : ChainLink) (id : ObjId) (fromHand isAction : Bool)
    (equippedAt : Option Zone := none) (recipient : Option AttackTarget := none) : ChainLink :=
  { link with
    defending := link.defending ++ [id]
    defendingFor := if link.additionalAttackRecipients.isEmpty then link.defendingFor
      else link.defendingFor ++ [(id, recipient.getD link.primaryAttackRecipient)]
    defendedFromHandCount := link.defendedFromHandCount + (if fromHand then 1 else 0)
    defendingFromHand := if fromHand then id :: link.defendingFromHand else link.defendingFromHand
    defendingEquipmentOrigins := (equippedAt.map (id, ·)).toList ++ link.defendingEquipmentOrigins
    defendedActionCount := link.defendedActionCount + (if isAction then 1 else 0) }

/-- Remove a defending card while preserving the link's defense history. -/
def ChainLink.removeDefender (link : ChainLink) (id : ObjId) (isAction : Bool) : ChainLink :=
  { link with
    defending := link.defending.filter (· != id)
    defendingFor := link.defendingFor.filter (·.1 != id)
    earlierDefenders := link.earlierDefenders.filter (· != id)
    defendingFromHand := link.defendingFromHand.filter (· != id)
    defendingEquipmentOrigins := link.defendingEquipmentOrigins.filter (·.1 != id)
    defendedActionCount := link.defendedActionCount - (if isAction then 1 else 0) }

/-- Active Combat Chain state while a combat chain is open (CR 3.5, 7.0).
`links` stores the most recent (active) chain link at the head (`links.head?`), followed by
previous links in reverse chronological order so Combo checks `links[1]?` in O(1). -/
structure CombatChain where
  /-- Public cards that each hero banished from their own soul on this chain. -/
  soulBanishments : List (PlayerId × ObjId) := []
  /-- Current step of the active chain link. -/
  step : CombatStep
  /-- Chain links on this combat chain, head being the active link. -/
  links : List ChainLink := []
  /-- Hero defense groups still to declare for a multi-target attack. -/
  remainingDefenseGroups : List PlayerId := []
  /-- A chosen order between attack targets controlled by the same player (CR 7.5.2c). -/
  damageTargetOrder : List AttackTarget := []
  /-- Actual damage dealt from Dagger sources by each hero since this chain opened. -/
  daggerDamage : List (PlayerId × Nat) := []
  /-- Defending cards whose state-based Mirage condition was already satisfied. -/
  mirageDefenders : List ObjId := []
  /-- Attack and defender pairs whose Phantasm conditions are currently satisfied (CR 8.3.13a). -/
  phantasmDefenses : List (ObjId × ObjId) := []
  /-- Source and ability index of each satisfied defending-card threshold. -/
  defendedThresholds : List (ObjId × Nat) := []
deriving DecidableEq, Repr

/-- Active (most recent) chain link on a combat chain, if any. -/
def CombatChain.activeLink? (cc : CombatChain) : Option ChainLink :=
  cc.links.head?

/-- Whether a weapon of this subtype hit for the player on the open combat chain. -/
def CombatChain.hitWithWeapon (chain : CombatChain) (player : PlayerId) (subtype : Subtype) : Bool :=
  chain.links.any fun link =>
    link.attacker == player && (link.hitWeaponSubtypes.contains subtype ||
      (subtype == .dagger && !link.flickedDaggerHits.isEmpty))

/-- Previous chain link on a combat chain, used for Combo checks (CR 8.3.6). -/
def CombatChain.prevLink? (cc : CombatChain) : Option ChainLink :=
  match cc.links with
  | _ :: prev :: _ => some prev
  | _ => none

/-- Read the link immediately before the specified attack on this combat chain (CR 3.5.4). -/
def CombatChain.prevLinkOf? (cc : CombatChain) (attack : ObjId) : Option ChainLink :=
  ((cc.links.dropWhile (fun link => link.attack != some attack)).drop 1).head?

/-- Replace the active (head) chain link of a combat chain. -/
def CombatChain.updateActiveLink (cc : CombatChain) (f : ChainLink → ChainLink) : CombatChain :=
  match cc.links with
  | cur :: older => { cc with links := f cur :: older }
  | [] => cc

end Fab

end
