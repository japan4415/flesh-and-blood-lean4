module

public import FabCards.ARD.AKO
public import FabCards.ARD.ASB
public import FabCards.ARD.AAZ
public import FabCards.ARD.AIO
public import FabCards.ARD.AJV
public import FabCards.ARD.AST
public import FabCards.ARD.AMX
public import FabCards.ARD.ASR
public import FabCards.ARD.APR
public import FabCards.ARD.AVS
public import FabCards.ARD.APS
public import FabCards.ARD.ARR
public import FabCards.ARD.AAC
public import FabCards.ARD.AHA
public import FabCards.ARD.AZS
public import FabCards.ARD.AOL

/-!
# Armory Deck logical cards

One module per Armory Deck product holds the effect IR overrides for the logical cards
whose first printing is that product. The generated metadata lives in `FabCards.ARD.Meta`;
cards that are reprints of an earlier set stay in that set's module.
-/

@[expose] public section

namespace FabCards.ARD

open Fab

/-- Logical cards first printed in an Armory Deck product. -/
def ardCards : List CardDef :=
  AKO.akoCards ++ ASB.asbCards ++ AAZ.aazCards ++ AIO.aioCards ++ AJV.ajvCards ++
  AST.astCards ++ AMX.amxCards ++ ASR.asrCards ++ APR.aprCards ++ AVS.avsCards ++
  APS.apsCards ++ ARR.arrCards ++ AAC.aacCards ++ AHA.ahaCards ++ AZS.azsCards ++
  AOL.aolCards

end FabCards.ARD

end
