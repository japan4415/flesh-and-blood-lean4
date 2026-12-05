module

/-!
# Card types, equipment slots, and subtypes

Functional types and subtypes printed in a card's type box (CR 2.14-2.16).
-/

@[expose] public section

namespace Fab

/-- Functional card types (CR 2.15). -/
inductive CardType where
  /-- Action card (CR 2.15.6a). -/
  | action
  /-- Attack Reaction card (CR 2.15.6b). -/
  | attackReaction
  /-- Block card (CR 2.15.6c). -/
  | block
  /-- Companion card. -/
  | companion
  /-- Defense Reaction card (CR 2.15.6d). -/
  | defenseReaction
  /-- Demi-Hero card (CR 2.15.6e). -/
  | demiHero
  /-- Equipment card (CR 2.15.6f). -/
  | equipment
  /-- Event card in the Smash Palace event deck. -/
  | event
  /-- Hero card (CR 2.15.6g). -/
  | hero
  /-- Instant card (CR 2.15.6h). -/
  | instant
  /-- Macro object (CR 2.15.6i). -/
  | macro
  /-- Mentor card (CR 2.15.6j). -/
  | mentor
  /-- A printed marker with no gameplay role. -/
  | placeholder
  /-- Resource card (CR 2.15.6k). -/
  | resource
  /-- Token object (CR 2.15.6l). -/
  | token
  /-- Weapon card (CR 2.15.6m). -/
  | weapon
deriving DecidableEq, Repr, Hashable

/-- The four armor equipment zones in the arena (CR 3.0, 3.1, 3.4, 3.8, 3.11). -/
inductive EquipSlot where
  /-- Head equipment zone. -/
  | head
  /-- Chest equipment zone. -/
  | chest
  /-- Arms equipment zone. -/
  | arms
  /-- Legs equipment zone. -/
  | legs
deriving DecidableEq, Repr, Hashable

/-- Card subtypes appearing after the dash in the type box (CR 2.16). -/
inductive Subtype where
  /-- Affliction subtype. -/
  | affliction
  /-- Ally subtype. -/
  | ally
  /-- Angel ally subtype. -/
  | angel
  /-- Arms equipment subtype. -/
  | arms
  /-- Arrow subtype. -/
  | arrow
  /-- Ash subtype. -/
  | ash
  /-- Attack action subtype. -/
  | attack
  /-- Aura subtype. -/
  | aura
  /-- Axe weapon subtype (MON: Hatchet of Body, Hatchet of Mind, Ravenous Meataxe). -/
  | axe
  /-- Base equipment subtype (for Evo). -/
  | base
  /-- Book equipment subtype. -/
  | book
  /-- Bow weapon subtype. -/
  | bow
  /-- Brush weapon subtype (JDG: Brush of Heavenly Rites). -/
  | brush
  /-- Chest equipment subtype. -/
  | chest
  /-- Chi resource subtype (CR 2.10). -/
  | chi
  /-- Cannon weapon subtype. -/
  | cannon
  /-- Cog item subtype. -/
  | cog
  /-- High Seas macro subtype. -/
  | highSeas
  /-- Log weapon subtype. -/
  | log
  /-- Lute weapon subtype (FAB: Hummingbird, Call of Adventure). -/
  | lute
  /-- Omens of the Third Age macro subtype. -/
  | omensOfTheThirdAge
  /-- Zombie ally subtype. -/
  | zombie
  /-- Claw weapon subtype. -/
  | claw
  /-- Club weapon subtype (WTR). -/
  | club
  /-- Construct subtype. -/
  | construct
  /-- Dagger weapon subtype (WTR). -/
  | dagger
  /-- Demon ally subtype (MON: Blasmophet, Ursur). -/
  | demon
  /-- Disease token subtype. -/
  | disease
  /-- Dragon ally subtype. -/
  | dragon
  /-- Evo equipment subtype. -/
  | evo
  /-- Fiddle subtype. -/
  | fiddle
  /-- Figment subtype. -/
  | figment
  /-- Flail weapon subtype. -/
  | flail
  /-- Gem resource subtype (WTR: Heart of Fyendal). -/
  | gem
  /-- Gun weapon subtype. -/
  | gun
  /-- Hammer weapon subtype (WTR). -/
  | hammer
  /-- Head equipment subtype. -/
  | head
  /-- Invocation subtype. -/
  | invocation
  /-- Item subtype (WTR). -/
  | item
  /-- Landmark subtype. -/
  | landmark
  /-- Legs equipment subtype. -/
  | legs
  /-- Mercenary subtype. -/
  | mercenary
  /-- Off-Hand equipment subtype (occupies a weapon zone). -/
  | offHand
  /-- One-handed weapon subtype (1H). -/
  | oneHanded
  /-- Orb weapon subtype. -/
  | orb
  /-- Pistol weapon subtype. -/
  | pistol
  /-- Pit-Fighter hero subtype (UPF / multiplayer). -/
  | pitFighter
  /-- Polearm weapon subtype. -/
  | polearm
  /-- Quiver equipment subtype (CR 8.2.15). -/
  | quiver
  /-- Rock weapon subtype. -/
  | rock
  /-- Rosetta macro subtype. -/
  | rosetta
  /-- Scepter weapon subtype. -/
  | scepter
  /-- Shuriken subtype. -/
  | shuriken
  /-- Scythe weapon subtype. -/
  | scythe
  /-- Scroll subtype. -/
  | scroll
  /-- Song subtype. -/
  | song
  /-- Staff weapon subtype. -/
  | staff
  /-- Sword weapon subtype (WTR). -/
  | sword
  /-- Two-handed weapon subtype (2H). -/
  | twoHanded
  /-- Wrench weapon subtype. -/
  | wrench
  /-- Young hero subtype (Blitz / Limited). -/
  | young
  /-- Trap subtype (CR 2.16). -/
  | trap
deriving DecidableEq, Repr, Hashable

/-- Map an armor subtype to its corresponding `EquipSlot`, if any. -/
def Subtype.toEquipSlot? : Subtype → Option EquipSlot
  | .head => some .head
  | .chest => some .chest
  | .arms => some .arms
  | .legs => some .legs
  | _ => none

end Fab

end
