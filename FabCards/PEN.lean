module

public import FabCards.PEN.Meta

@[expose] public section

namespace FabCards.PEN

open Fab FabCards.PEN.Meta

/-- Shamanic Shinbones has Arcane Barrier 1. -/
def PEN_005 : CardDef := { PEN_005_meta with status := .full }

/-- Enclosed Firemind has Arcane Barrier 1. -/
def PEN_016 : CardDef := { PEN_016_meta with status := .full }

/-- Helm of Might and Magic has Blade Break and Spellvoid 1. -/
def PEN_093 : CardDef := { PEN_093_meta with status := .full }

/-- Aetherstorm Wellingtons has Arcane Barrier 2. -/
def PEN_110 : CardDef := { PEN_110_meta with status := .full }

/-- Logical cards first printed in Compendium of Rathe. -/
def penCards : List CardDef :=
  let overrides := [PEN_005, PEN_016, PEN_093, PEN_110]
  Meta.allMeta.map fun base => (overrides.find? (fun card => card.id == base.id)).getD base

end FabCards.PEN

end
