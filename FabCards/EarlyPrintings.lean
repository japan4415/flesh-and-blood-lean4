module

public import Fab.Core.Ids
public import FabCards.CRU.Meta
public import FabCards.MON.Meta
public import FabCards.ELE.Meta
public import FabCards.EVR.Meta
public import FabCards.HistoryPack1
public import FabCards.RVD.Meta
public import FabCards.UPR.Meta
public import FabCards.DYN.Meta
public import FabCards.OUT.Meta
public import FabCards.DTD.Meta
public import FabCards.TCC.Meta
public import FabCards.EVO.Meta
public import FabCards.HVY.Meta
public import FabCards.MST.Meta
public import FabCards.FST.Meta
public import FabCards.ROS.Meta
public import FabCards.HNT.Meta
public import FabCards.SEA.Meta
public import FabCards.MPG.Meta
public import FabCards.SUP.Meta
public import FabCards.PEN.Meta
public import FabCards.OMN.Meta
public import FabCards.MPW.Meta
public import FabCards.IAR.Meta
public import FabCards.MPA.Meta
public import FabCards.HistoryPack2

/-!
# Early printings

Collector numbers from early products that share a logical card with another printing.
-/

@[expose] public section

namespace FabCards

open Fab

/-- Resolve an early collector number to an existing, stable logical card identifier. -/
def earlyPrintingCardId? : String → Option CardId
  -- The four Slingshot Underground artist proofs use the equivalent WTR cards
  -- under the authorized-test-print list (TRP A.6).
  | "OXO001" | "OXO001-P" => some ⟨"WTR_155"⟩
  | "OXO002" | "OXO002-P" => some ⟨"WTR_156"⟩
  | "OXO003" | "OXO003-P" => some ⟨"WTR_157"⟩
  | "OXO004" | "OXO004-P" => some ⟨"WTR_158"⟩
  | "IRA001" | "IRA001-P" => some ⟨"IRA_001"⟩
  | "IRA002" | "IRA002-P" => some ⟨"IRA_002"⟩
  | "IRA003" | "IRA003-P" => some ⟨"IRA_003_Y"⟩
  | "IRA004" | "IRA004-P" => some ⟨"IRA_004_Y"⟩
  | "IRA005" | "IRA005-P" => some ⟨"IRA_005_Y"⟩
  | "IRA006" | "IRA006-P" => some ⟨"IRA_006_R"⟩
  | "IRA007" | "IRA007-P" => some ⟨"IRA_007_R"⟩
  | "IRA008" | "IRA008-P" => some ⟨"WTR_100_B"⟩
  | "IRA009" | "IRA009-P" => some ⟨"WTR_191_R"⟩
  | "IRA010" | "IRA010-P" => some ⟨"IRA_010_B"⟩
  | "IRA011" | "IRA011-P" => some ⟨"IRA_011_B"⟩
  | "IRA012" | "IRA012-P" => some ⟨"IRA_012_Y"⟩
  -- The first LGS promo print run shares logical cards with the WTR booster.
  | "LGS001" | "LGS001-P" => some ⟨"WTR_003"⟩
  | "LGS002" | "LGS002-P" => some ⟨"WTR_040"⟩
  | "LGS003" | "LGS003-P" => some ⟨"WTR_078"⟩
  | "LGS004" | "LGS004-P" => some ⟨"WTR_115"⟩
  | "LGS005" | "LGS005-P" => some ⟨"WTR_031_B"⟩
  | "LGS006" | "LGS006-P" => some ⟨"WTR_054_R"⟩
  | "LGS007" | "LGS007-P" => some ⟨"WTR_110_R"⟩
  | "LGS008" | "LGS008-P" => some ⟨"WTR_132_R"⟩
  -- Welcome to Rathe Hero Deck — Bravo.
  | "BVO001" => some ⟨"WTR_038"⟩
  | "BVO002" => some ⟨"WTR_039"⟩
  | "BVO003" => some ⟨"WTR_040"⟩
  | "BVO004" => some ⟨"WTR_042"⟩
  | "BVO005" => some ⟨"WTR_156"⟩
  | "BVO006" => some ⟨"WTR_153"⟩
  | "BVO007" => some ⟨"WTR_158"⟩
  | "BVO008" => some ⟨"WTR_057_R"⟩
  | "BVO009" => some ⟨"WTR_060_R"⟩
  | "BVO010" => some ⟨"WTR_066_R"⟩
  | "BVO011" => some ⟨"WTR_048_R"⟩
  | "BVO012" => some ⟨"WTR_069_R"⟩
  | "BVO013" => some ⟨"WTR_067_Y"⟩
  | "BVO014" => some ⟨"WTR_070_Y"⟩
  | "BVO015" => some ⟨"IRA_012_Y"⟩
  | "BVO016" => some ⟨"WTR_059_B"⟩
  | "BVO017" => some ⟨"WTR_062_B"⟩
  | "BVO018" => some ⟨"WTR_065_B"⟩
  | "BVO019" => some ⟨"WTR_050_B"⟩
  | "BVO020" => some ⟨"WTR_053_B"⟩
  | "BVO021" => some ⟨"WTR_056_B"⟩
  | "BVO022" => some ⟨"WTR_074_B"⟩
  | "BVO023" => some ⟨"WTR_178_B"⟩
  | "BVO024" => some ⟨"WTR_190_B"⟩
  | "BVO025" => some ⟨"WTR_166_B"⟩
  | "BVO026" => some ⟨"WTR_202_B"⟩
  | "BVO027" => some ⟨"WTR_208_B"⟩
  | "BVO028" => some ⟨"WTR_171_B"⟩
  | "BVO029" => some ⟨"WTR_223_B"⟩
  -- Welcome to Rathe Hero Deck — Dorinthea.
  | "TEA001" => some ⟨"WTR_113"⟩
  | "TEA002" => some ⟨"WTR_114"⟩
  | "TEA003" => some ⟨"WTR_115"⟩
  | "TEA004" => some ⟨"WTR_151"⟩
  | "TEA005" => some ⟨"WTR_156"⟩
  | "TEA006" => some ⟨"WTR_157"⟩
  | "TEA007" => some ⟨"WTR_117"⟩
  | "TEA008" => some ⟨"WTR_135_R"⟩
  | "TEA009" => some ⟨"WTR_138_R"⟩
  | "TEA010" => some ⟨"WTR_123_R"⟩
  | "TEA011" => some ⟨"WTR_126_R"⟩
  | "TEA012" => some ⟨"WTR_144_R"⟩
  | "TEA013" => some ⟨"WTR_147_R"⟩
  | "TEA014" => some ⟨"WTR_141_R"⟩
  | "TEA015" => some ⟨"WTR_203_R"⟩
  | "TEA016" => some ⟨"WTR_209_R"⟩
  | "TEA017" => some ⟨"WTR_139_Y"⟩
  | "TEA018" => some ⟨"WTR_130_Y"⟩
  | "TEA019" => some ⟨"IRA_012_Y"⟩
  | "TEA020" => some ⟨"WTR_137_B"⟩
  | "TEA021" => some ⟨"WTR_134_B"⟩
  | "TEA022" => some ⟨"WTR_146_B"⟩
  | "TEA023" => some ⟨"WTR_149_B"⟩
  | "TEA024" => some ⟨"WTR_143_B"⟩
  | "TEA025" => some ⟨"WTR_131_B"⟩
  | "TEA026" => some ⟨"WTR_184_B"⟩
  | "TEA027" => some ⟨"WTR_196_B"⟩
  | "TEA028" => some ⟨"WTR_170_B"⟩
  | "TEA029" => some ⟨"WTR_175_B"⟩
  | "TEA030" => some ⟨"WTR_225"⟩
  -- Welcome to Rathe Hero Deck — Katsu.
  | "KSU001" => some ⟨"WTR_076"⟩
  | "KSU002" => some ⟨"WTR_077"⟩
  | "KSU003" => some ⟨"WTR_078"⟩
  | "KSU004" => some ⟨"WTR_078"⟩
  | "KSU005" => some ⟨"WTR_155"⟩
  | "KSU006" => some ⟨"WTR_152"⟩
  | "KSU007" => some ⟨"WTR_080"⟩
  | "KSU008" => some ⟨"WTR_158"⟩
  | "KSU009" => some ⟨"WTR_089_R"⟩
  | "KSU010" => some ⟨"WTR_086_R"⟩
  | "KSU011" => some ⟨"WTR_098_R"⟩
  | "KSU012" => some ⟨"WTR_101_R"⟩
  | "KSU013" => some ⟨"WTR_095_R"⟩
  | "KSU014" => some ⟨"WTR_104_R"⟩
  | "KSU015" => some ⟨"WTR_107_R"⟩
  | "KSU016" => some ⟨"WTR_110_R"⟩
  | "KSU017" => some ⟨"WTR_191_R"⟩
  | "KSU018" => some ⟨"WTR_102_Y"⟩
  | "KSU019" => some ⟨"WTR_105_Y"⟩
  | "KSU020" => some ⟨"WTR_108_Y"⟩
  | "KSU021" => some ⟨"IRA_012_Y"⟩
  | "KSU022" => some ⟨"WTR_088_B"⟩
  | "KSU023" => some ⟨"WTR_100_B"⟩
  | "KSU024" => some ⟨"WTR_112_B"⟩
  | "KSU025" => some ⟨"WTR_094_B"⟩
  | "KSU026" => some ⟨"WTR_196_B"⟩
  | "KSU027" => some ⟨"WTR_205_B"⟩
  | "KSU028" => some ⟨"IRA_011_B"⟩
  | "KSU029" => some ⟨"WTR_170_B"⟩
  | "KSU030" => some ⟨"WTR_175_B"⟩
  -- Welcome to Rathe Hero Deck — Rhinar.
  | "RNR001" => some ⟨"WTR_001"⟩
  | "RNR002" => some ⟨"WTR_002"⟩
  | "RNR003" => some ⟨"WTR_003"⟩
  | "RNR004" => some ⟨"WTR_155"⟩
  | "RNR005" => some ⟨"WTR_005"⟩
  | "RNR006" => some ⟨"WTR_157"⟩
  | "RNR007" => some ⟨"WTR_154"⟩
  | "RNR008" => some ⟨"WTR_011_R"⟩
  | "RNR009" => some ⟨"WTR_023_R"⟩
  | "RNR010" => some ⟨"WTR_014_R"⟩
  | "RNR011" => some ⟨"WTR_020_R"⟩
  | "RNR012" => some ⟨"WTR_026_R"⟩
  | "RNR013" => some ⟨"WTR_029_R"⟩
  | "RNR014" => some ⟨"WTR_032_R"⟩
  | "RNR015" => some ⟨"WTR_164_R"⟩
  | "RNR016" => some ⟨"WTR_021_Y"⟩
  | "RNR017" => some ⟨"WTR_027_Y"⟩
  | "RNR018" => some ⟨"WTR_018_Y"⟩
  | "RNR019" => some ⟨"WTR_177_Y"⟩
  | "RNR020" => some ⟨"WTR_189_Y"⟩
  | "RNR021" => some ⟨"WTR_201_Y"⟩
  | "RNR022" => some ⟨"IRA_012_Y"⟩
  | "RNR023" => some ⟨"WTR_031_B"⟩
  | "RNR024" => some ⟨"WTR_034_B"⟩
  | "RNR025" => some ⟨"WTR_019_B"⟩
  | "RNR026" => some ⟨"WTR_037_B"⟩
  | "RNR027" => some ⟨"WTR_184_B"⟩
  | "RNR028" => some ⟨"WTR_196_B"⟩
  | "RNR029" => some ⟨"WTR_172_B"⟩
  | "RNR030" => some ⟨"WTR_175_B"⟩
  | "RNR031" => some ⟨"WTR_225"⟩
  -- Mighty Ape special-use promo, distributed at Auckland Armageddon in October 2019.
  | "LSS002" | "LSS002-P" => some ⟨"LSS_002_Y"⟩
  -- The Calling and Road to Nationals prize printings, and 2019 participation heroes.
  | "FAB001" | "FAB001-P" | "FAB002" | "FAB002-P" => some ⟨"WTR_150"⟩
  | "HER005" | "HER005-P" => some ⟨"WTR_002"⟩
  | "HER006" | "HER006-P" => some ⟨"WTR_039"⟩
  | "HER007" | "HER007-P" => some ⟨"WTR_077"⟩
  | "HER008" | "HER008-P" => some ⟨"WTR_114"⟩
  -- Adult WTR heroes from the 2020 Auckland Calling and CRU purchase promotions.
  | "HER001" | "HER001-P" | "HER021" | "HER021-P" => some ⟨"WTR_001"⟩
  | "HER002" | "HER002-P" | "HER022" | "HER022-P" => some ⟨"WTR_038"⟩
  | "HER003" | "HER003-P" | "HER023" | "HER023-P" => some ⟨"WTR_076"⟩
  | "HER004" | "HER004-P" | "HER024" | "HER024-P" => some ⟨"WTR_113"⟩
  | "ARC000" => some ⟨"ARC_000_B"⟩
  | "ARC001" | "HER017" | "HER017-P" | "HER009" | "HER009-P" => some ⟨"ARC_001"⟩
  | "ARC002" | "HER013" | "HER013-P" => some ⟨"ARC_002"⟩
  | "ARC003" | "LGS009" | "LGS009-P" => some ⟨"ARC_003"⟩
  | "ARC004" => some ⟨"ARC_004"⟩
  | "ARC005" => some ⟨"ARC_005"⟩
  | "ARC006" => some ⟨"ARC_006_R"⟩
  | "ARC007" => some ⟨"ARC_007_B"⟩
  | "ARC008" => some ⟨"ARC_008_R"⟩
  | "ARC009" => some ⟨"ARC_009_Y"⟩
  | "ARC010" => some ⟨"ARC_010_R"⟩
  | "ARC011" => some ⟨"ARC_011_R"⟩
  | "ARC012" => some ⟨"ARC_012_Y"⟩
  | "ARC013" => some ⟨"ARC_013_B"⟩
  | "ARC014" => some ⟨"ARC_014_R"⟩
  | "ARC015" => some ⟨"ARC_015_Y"⟩
  | "ARC016" => some ⟨"ARC_016_B"⟩
  | "ARC017" => some ⟨"ARC_017_Y"⟩
  | "ARC018" => some ⟨"ARC_018_B"⟩
  | "ARC019" => some ⟨"ARC_019_R"⟩
  | "ARC020" | "LGS013" | "LGS013-P" => some ⟨"ARC_020_R"⟩
  | "ARC021" => some ⟨"ARC_021_Y"⟩
  | "ARC022" => some ⟨"ARC_022_B"⟩
  | "ARC023" => some ⟨"ARC_023_R"⟩
  | "ARC024" => some ⟨"ARC_024_Y"⟩
  | "ARC025" => some ⟨"ARC_025_B"⟩
  | "ARC026" => some ⟨"ARC_026_R"⟩
  | "ARC027" => some ⟨"ARC_027_Y"⟩
  | "ARC028" => some ⟨"ARC_028_B"⟩
  | "ARC029" => some ⟨"ARC_029_R"⟩
  | "ARC030" => some ⟨"ARC_030_Y"⟩
  | "ARC031" => some ⟨"ARC_031_B"⟩
  | "ARC032" => some ⟨"ARC_032_R"⟩
  | "ARC033" => some ⟨"ARC_033_Y"⟩
  | "ARC034" => some ⟨"ARC_034_B"⟩
  | "ARC035" => some ⟨"ARC_035_Y"⟩
  | "ARC036" => some ⟨"ARC_036_R"⟩
  | "ARC037" => some ⟨"ARC_037_B"⟩
  | "ARC038" | "HER018" | "HER018-P" | "HER010" | "HER010-P" => some ⟨"ARC_038"⟩
  | "ARC039" | "HER014" | "HER014-P" => some ⟨"ARC_039"⟩
  | "ARC040" | "LGS010" | "LGS010-P" => some ⟨"ARC_040"⟩
  | "ARC041" => some ⟨"ARC_041"⟩
  | "ARC042" => some ⟨"ARC_042"⟩
  | "ARC043" => some ⟨"ARC_043_R"⟩
  | "ARC044" => some ⟨"ARC_044_R"⟩
  | "ARC045" => some ⟨"ARC_045_R"⟩
  | "ARC046" => some ⟨"ARC_046_B"⟩
  | "ARC047" => some ⟨"ARC_047_Y"⟩
  | "ARC048" => some ⟨"ARC_048_R"⟩
  | "ARC049" => some ⟨"ARC_049_Y"⟩
  | "ARC050" => some ⟨"ARC_050_B"⟩
  | "ARC051" => some ⟨"ARC_051_R"⟩
  | "ARC052" => some ⟨"ARC_052_Y"⟩
  | "ARC053" => some ⟨"ARC_053_B"⟩
  | "ARC054" => some ⟨"ARC_054_R"⟩
  | "ARC055" => some ⟨"ARC_055_Y"⟩
  | "ARC056" => some ⟨"ARC_056_B"⟩
  | "ARC057" => some ⟨"ARC_057_R"⟩
  | "ARC058" => some ⟨"ARC_058_Y"⟩
  | "ARC059" => some ⟨"ARC_059_B"⟩
  | "ARC060" => some ⟨"ARC_060_R"⟩
  | "ARC061" => some ⟨"ARC_061_Y"⟩
  | "ARC062" => some ⟨"ARC_062_B"⟩
  | "ARC063" => some ⟨"ARC_063_R"⟩
  | "ARC064" => some ⟨"ARC_064_Y"⟩
  | "ARC065" => some ⟨"ARC_065_B"⟩
  | "ARC066" => some ⟨"ARC_066_R"⟩
  | "ARC067" => some ⟨"ARC_067_Y"⟩
  | "ARC068" => some ⟨"ARC_068_B"⟩
  | "ARC069" => some ⟨"ARC_069_R"⟩
  | "ARC070" => some ⟨"ARC_070_Y"⟩
  | "ARC071" => some ⟨"ARC_071_B"⟩
  | "ARC072" | "LGS014" | "LGS014-P" => some ⟨"ARC_072_R"⟩
  | "ARC073" => some ⟨"ARC_073_Y"⟩
  | "ARC074" => some ⟨"ARC_074_B"⟩
  | "ARC075" | "HER019" | "HER019-P" | "HER011" | "HER011-P" => some ⟨"ARC_075"⟩
  | "ARC076" | "HER015" | "HER015-P" => some ⟨"ARC_076"⟩
  | "ARC077" | "ARC077-T" | "LGS011" | "LGS011-P" => some ⟨"ARC_077"⟩
  | "ARC078" | "ARC078-L" => some ⟨"ARC_078"⟩
  | "ARC079" => some ⟨"ARC_079"⟩
  | "ARC080" => some ⟨"ARC_080_R"⟩
  | "ARC081" => some ⟨"ARC_081_R"⟩
  | "ARC082" => some ⟨"ARC_082_Y"⟩
  | "ARC083" => some ⟨"ARC_083_B"⟩
  | "ARC084" => some ⟨"ARC_084_B"⟩
  | "ARC085" => some ⟨"ARC_085_R"⟩
  | "ARC086" => some ⟨"ARC_086_Y"⟩
  | "ARC087" => some ⟨"ARC_087_B"⟩
  | "ARC088" | "LGS015" | "LGS015-P" => some ⟨"ARC_088_R"⟩
  | "ARC089" => some ⟨"ARC_089_Y"⟩
  | "ARC090" => some ⟨"ARC_090_B"⟩
  | "ARC091" => some ⟨"ARC_091_R"⟩
  | "ARC092" => some ⟨"ARC_092_Y"⟩
  | "ARC093" => some ⟨"ARC_093_B"⟩
  | "ARC094" => some ⟨"ARC_094_R"⟩
  | "ARC095" => some ⟨"ARC_095_Y"⟩
  | "ARC096" => some ⟨"ARC_096_B"⟩
  | "ARC097" => some ⟨"ARC_097_R"⟩
  | "ARC098" => some ⟨"ARC_098_Y"⟩
  | "ARC099" => some ⟨"ARC_099_B"⟩
  | "ARC100" => some ⟨"ARC_100_R"⟩
  | "ARC101" => some ⟨"ARC_101_Y"⟩
  | "ARC102" => some ⟨"ARC_102_B"⟩
  | "ARC103" => some ⟨"ARC_103_R"⟩
  | "ARC104" => some ⟨"ARC_104_Y"⟩
  | "ARC105" => some ⟨"ARC_105_B"⟩
  | "ARC106" => some ⟨"ARC_106_R"⟩
  | "ARC107" => some ⟨"ARC_107_Y"⟩
  | "ARC108" => some ⟨"ARC_108_B"⟩
  | "ARC109" => some ⟨"ARC_109_R"⟩
  | "ARC110" => some ⟨"ARC_110_Y"⟩
  | "ARC111" => some ⟨"ARC_111_B"⟩
  | "ARC112" | "ARC112-T" => some ⟨"ARC_112"⟩
  | "ARC113" | "HER020" | "HER020-P" | "HER012" | "HER012-P" => some ⟨"ARC_113"⟩
  | "ARC114" | "HER016" | "HER016-P" => some ⟨"ARC_114"⟩
  | "ARC115" | "LGS012" | "LGS012-P" => some ⟨"ARC_115"⟩
  | "ARC116" => some ⟨"ARC_116"⟩
  | "ARC117" => some ⟨"ARC_117"⟩
  | "ARC118" => some ⟨"ARC_118_R"⟩
  | "ARC119" => some ⟨"ARC_119_Y"⟩
  | "ARC120" => some ⟨"ARC_120_R"⟩
  | "ARC121" => some ⟨"ARC_121_Y"⟩
  | "ARC122" => some ⟨"ARC_122_R"⟩
  | "ARC123" => some ⟨"ARC_123_R"⟩
  | "ARC124" => some ⟨"ARC_124_Y"⟩
  | "ARC125" => some ⟨"ARC_125_B"⟩
  | "ARC126" => some ⟨"ARC_126_R"⟩
  | "ARC127" => some ⟨"ARC_127_Y"⟩
  | "ARC128" => some ⟨"ARC_128_B"⟩
  | "ARC129" => some ⟨"ARC_129_R"⟩
  | "ARC130" => some ⟨"ARC_130_Y"⟩
  | "ARC131" => some ⟨"ARC_131_B"⟩
  | "ARC132" => some ⟨"ARC_132_R"⟩
  | "ARC133" => some ⟨"ARC_133_Y"⟩
  | "ARC134" => some ⟨"ARC_134_B"⟩
  | "ARC135" => some ⟨"ARC_135_R"⟩
  | "ARC136" => some ⟨"ARC_136_Y"⟩
  | "ARC137" => some ⟨"ARC_137_B"⟩
  | "ARC138" => some ⟨"ARC_138_R"⟩
  | "ARC139" => some ⟨"ARC_139_Y"⟩
  | "ARC140" => some ⟨"ARC_140_B"⟩
  | "ARC141" => some ⟨"ARC_141_R"⟩
  | "ARC142" => some ⟨"ARC_142_Y"⟩
  | "ARC143" => some ⟨"ARC_143_B"⟩
  | "ARC144" => some ⟨"ARC_144_R"⟩
  | "ARC145" => some ⟨"ARC_145_Y"⟩
  | "ARC146" => some ⟨"ARC_146_B"⟩
  | "ARC147" | "LGS016" | "LGS016-P" => some ⟨"ARC_147_R"⟩
  | "ARC148" => some ⟨"ARC_148_Y"⟩
  | "ARC149" => some ⟨"ARC_149_B"⟩
  | "ARC150" => some ⟨"ARC_150"⟩
  | "ARC151" => some ⟨"ARC_151"⟩
  | "ARC152" => some ⟨"ARC_152"⟩
  | "ARC153" => some ⟨"ARC_153"⟩
  | "ARC154" => some ⟨"ARC_154"⟩
  | "ARC155" => some ⟨"ARC_155"⟩
  | "ARC156" => some ⟨"ARC_156"⟩
  | "ARC157" => some ⟨"ARC_157"⟩
  | "ARC158" => some ⟨"ARC_158"⟩
  | "ARC159" => some ⟨"ARC_159_R"⟩
  | "ARC160" => some ⟨"ARC_160_Y"⟩
  | "ARC161" => some ⟨"ARC_161_B"⟩
  | "ARC162" => some ⟨"ARC_162_R"⟩
  | "ARC163" => some ⟨"ARC_163_B"⟩
  | "ARC164" => some ⟨"ARC_164_R"⟩
  | "ARC165" => some ⟨"ARC_165_Y"⟩
  | "ARC166" => some ⟨"ARC_166_B"⟩
  | "ARC167" => some ⟨"ARC_167_R"⟩
  | "ARC168" => some ⟨"ARC_168_Y"⟩
  | "ARC169" => some ⟨"ARC_169_B"⟩
  | "ARC170" => some ⟨"ARC_170_R"⟩
  | "ARC171" => some ⟨"ARC_171_Y"⟩
  | "ARC172" => some ⟨"ARC_172_B"⟩
  | "ARC173" => some ⟨"ARC_173_R"⟩
  | "ARC174" => some ⟨"ARC_174_Y"⟩
  | "ARC175" => some ⟨"ARC_175_B"⟩
  | "ARC176" => some ⟨"ARC_176_R"⟩
  | "ARC177" => some ⟨"ARC_177_Y"⟩
  | "ARC178" => some ⟨"ARC_178_B"⟩
  | "ARC179" => some ⟨"ARC_179_R"⟩
  | "ARC180" => some ⟨"ARC_180_Y"⟩
  | "ARC181" => some ⟨"ARC_181_B"⟩
  | "ARC182" => some ⟨"ARC_182_R"⟩
  | "ARC183" => some ⟨"ARC_183_Y"⟩
  | "ARC184" => some ⟨"ARC_184_B"⟩
  | "ARC185" => some ⟨"ARC_185_R"⟩
  | "ARC186" => some ⟨"ARC_186_Y"⟩
  | "ARC187" => some ⟨"ARC_187_B"⟩
  | "ARC188" => some ⟨"ARC_188_R"⟩
  | "ARC189" => some ⟨"ARC_189_Y"⟩
  | "ARC190" => some ⟨"ARC_190_B"⟩
  | "ARC191" => some ⟨"ARC_191_R"⟩
  | "ARC192" => some ⟨"ARC_192_Y"⟩
  | "ARC193" => some ⟨"ARC_193_B"⟩
  | "ARC194" => some ⟨"ARC_194_R"⟩
  | "ARC195" => some ⟨"ARC_195_Y"⟩
  | "ARC196" => some ⟨"ARC_196_B"⟩
  | "ARC197" => some ⟨"ARC_197_R"⟩
  | "ARC198" => some ⟨"ARC_198_Y"⟩
  | "ARC199" => some ⟨"ARC_199_B"⟩
  | "ARC200" => some ⟨"ARC_200_R"⟩
  | "ARC201" => some ⟨"ARC_201_Y"⟩
  | "ARC202" => some ⟨"ARC_202_B"⟩
  | "ARC203" => some ⟨"ARC_203_R"⟩
  | "ARC204" => some ⟨"ARC_204_Y"⟩
  | "ARC205" => some ⟨"ARC_205_B"⟩
  | "ARC206" => some ⟨"ARC_206_R"⟩
  | "ARC207" => some ⟨"ARC_207_Y"⟩
  | "ARC208" => some ⟨"ARC_208_B"⟩
  | "ARC209" => some ⟨"ARC_209_R"⟩
  | "ARC210" => some ⟨"ARC_210_Y"⟩
  | "ARC211" => some ⟨"ARC_211_B"⟩
  | "ARC212" => some ⟨"ARC_212_R"⟩
  | "ARC213" => some ⟨"ARC_213_Y"⟩
  | "ARC214" => some ⟨"ARC_214_B"⟩
  | "ARC215" => some ⟨"ARC_215_R"⟩
  | "ARC216" => some ⟨"ARC_216_Y"⟩
  | "ARC217" => some ⟨"ARC_217_B"⟩
  -- Arcane Rising reprint of the existing WTR resource.
  | "ARC218" => some ⟨"WTR_224_Y"⟩
  -- Early prize printings and the limited-event reference cards.
  | "HER000" | "HER000-P" => some ⟨"IRA_001"⟩
  | "FAB003" | "FAB003-P" => some ⟨"WTR_004"⟩
  | "FAB004" | "FAB004-P" => some ⟨"WTR_041"⟩
  | "FAB005" | "FAB005-P" => some ⟨"WTR_079"⟩
  | "FAB006" | "FAB006-P" => some ⟨"WTR_116"⟩
  | "FAB007" | "FAB007-P" => some ⟨"ARC_150"⟩
  | "FAB008" | "FAB008-P" => some ⟨"ARC_004"⟩
  | "FAB009" | "FAB009-P" => some ⟨"ARC_041"⟩
  | "FAB010" | "FAB010-P" => some ⟨"ARC_078"⟩
  | "FAB011" | "FAB011-P" => some ⟨"ARC_116"⟩
  -- Participation prizes for 2020 Road to Nationals and the Team Covenant promo.
  | "FAB012" | "FAB012-P" => some ⟨"WTR_170_B"⟩
  | "FAB013" | "FAB013-P" => some ⟨"WTR_171_B"⟩
  | "FAB014" | "FAB014-P" => some ⟨"WTR_172_B"⟩
  | "FAB015" | "FAB015-P" => some ⟨"WTR_191_R"⟩
  -- Skirmish season 1 and Armory Kit season 3.
  | "LGS017" => some ⟨"WTR_098_R"⟩
  | "LGS018" => some ⟨"WTR_099_Y"⟩
  | "LGS019" => some ⟨"WTR_100_B"⟩
  | "LGS020" => some ⟨"WTR_029_R"⟩
  | "LGS021" => some ⟨"WTR_030_Y"⟩
  | "LGS022" => some ⟨"WTR_031_B"⟩
  | "LGS023" => some ⟨"WTR_054_R"⟩
  | "LGS024" => some ⟨"WTR_055_Y"⟩
  | "LGS025" => some ⟨"WTR_056_B"⟩
  | "LGS026" => some ⟨"WTR_110_R"⟩
  | "LGS027" => some ⟨"WTR_111_Y"⟩
  | "LGS028" => some ⟨"WTR_112_B"⟩
  | "LGS029" => some ⟨"WTR_132_R"⟩
  | "LGS030" => some ⟨"WTR_133_Y"⟩
  | "LGS031" => some ⟨"WTR_134_B"⟩
  | "LGS032" => some ⟨"ARC_020_R"⟩
  | "LGS033" => some ⟨"ARC_021_Y"⟩
  | "LGS034" => some ⟨"ARC_022_B"⟩
  | "LGS035" => some ⟨"ARC_072_R"⟩
  | "LGS036" => some ⟨"ARC_073_Y"⟩
  | "LGS037" => some ⟨"ARC_074_B"⟩
  | "LGS038" => some ⟨"ARC_088_R"⟩
  | "LGS039" => some ⟨"ARC_089_Y"⟩
  | "LGS040" => some ⟨"ARC_090_B"⟩
  | "LGS041" => some ⟨"ARC_147_R"⟩
  | "LGS042" => some ⟨"ARC_148_Y"⟩
  | "LGS043" => some ⟨"ARC_149_B"⟩
  -- Monarch prerelease and Armory Kit season 4.
  | "LGS044" => some ⟨"MON_087_Y"⟩
  | "LGS045" => some ⟨"MON_218_B"⟩
  | "LGS046" => some ⟨"MON_155"⟩
  | "LGS047" => some ⟨"MON_221"⟩
  | "LGS048" => some ⟨"MON_088"⟩
  | "LGS049" => some ⟨"MON_105"⟩
  | "LGS050" => some ⟨"MON_106"⟩
  | "LGS051" => some ⟨"MON_223_R"⟩
  | "LGS052" => some ⟨"MON_224_Y"⟩
  | "LGS053" => some ⟨"MON_225_B"⟩
  | "LGS054" => some ⟨"MON_095_R"⟩
  | "LGS055" => some ⟨"MON_096_Y"⟩
  | "LGS056" => some ⟨"MON_097_B"⟩
  | "LGS057" => some ⟨"MON_232_R"⟩
  | "LGS058" => some ⟨"MON_233_Y"⟩
  | "LGS059" => some ⟨"MON_234_B"⟩
  | "LGS060" => some ⟨"MON_110_R"⟩
  | "LGS061" => some ⟨"MON_111_Y"⟩
  | "LGS062" => some ⟨"MON_112_B"⟩
  -- Armory Kit season 3 heroes.
  | "HER025" => some ⟨"CRU_002"⟩
  | "HER026" => some ⟨"CRU_047"⟩
  | "HER027" => some ⟨"CRU_099"⟩
  | "HER028" => some ⟨"CRU_118"⟩
  | "HER029" => some ⟨"CRU_077"⟩
  -- Monarch adult and young hero promos.
  | "HER030" => some ⟨"MON_001"⟩
  | "HER031" => some ⟨"MON_029"⟩
  | "HER032" => some ⟨"MON_119"⟩
  | "HER033" => some ⟨"MON_153"⟩
  | "HER034" => some ⟨"MON_002"⟩
  | "HER035" => some ⟨"MON_030"⟩
  | "HER036" => some ⟨"MON_120"⟩
  | "HER037" => some ⟨"MON_154"⟩
  | "HER038" => some ⟨"MON_001"⟩
  | "HER039" => some ⟨"MON_029"⟩
  | "HER040" => some ⟨"MON_119"⟩
  | "HER041" => some ⟨"MON_153"⟩
  -- Monarch-era Armory, premier event, judge, and exclusive promos.
  | "FAB016" => some ⟨"WTR_162_B"⟩
  | "FAB017" => some ⟨"MON_060"⟩
  | "FAB018" => some ⟨"MON_187"⟩
  | "FAB019" => some ⟨"MON_089"⟩
  | "FAB020" => some ⟨"MON_107"⟩
  | "FAB021" => some ⟨"MON_219"⟩
  | "FAB022" => some ⟨"MON_220"⟩
  | "FAB023" => some ⟨"MON_135_R"⟩
  | "FAB024" => some ⟨"ARC_200_R"⟩
  | "FAB025" => some ⟨"MON_011_Y"⟩
  | "FAB026" => some ⟨"MON_012_Y"⟩
  | "FAB027" => some ⟨"MON_013_Y"⟩
  | "FAB028" => some ⟨"MON_007_Y"⟩
  | "FAB029" => some ⟨"MON_014_R"⟩
  | "FAB030" => some ⟨"MON_015_Y"⟩
  | "FAB031" => some ⟨"MON_016_B"⟩
  | "FAB032" => some ⟨"MON_020_R"⟩
  | "FAB033" => some ⟨"MON_021_Y"⟩
  | "FAB034" => some ⟨"MON_022_B"⟩
  | "FAB035" => some ⟨"MON_026_R"⟩
  | "FAB036" => some ⟨"MON_027_Y"⟩
  | "FAB037" => some ⟨"MON_028_B"⟩
  | "FAB038" => some ⟨"MON_203_R"⟩
  | "FAB039" => some ⟨"MON_204_Y"⟩
  | "FAB040" => some ⟨"MON_205_B"⟩
  | "FAB041" => some ⟨"MON_219"⟩
  | "FAB042" => some ⟨"MON_220"⟩
  | "FAB043" => some ⟨"PSM_002"⟩
  | "FAB044" => some ⟨"BOL_002"⟩
  | "FAB045" => some ⟨"LEV_002"⟩
  | "FAB046" => some ⟨"CHN_002"⟩
  | "XXX001" => some ⟨"WTR_114"⟩
  | "XXX002" => some ⟨"WTR_039"⟩
  | "XXX003" => some ⟨"WTR_002"⟩
  | "XXX004" => some ⟨"WTR_077"⟩
  | "XXX005" => some ⟨"WTR_003"⟩
  | "XXX006" => some ⟨"WTR_040"⟩
  | "XXX007" => some ⟨"WTR_115"⟩
  | "XXX008" => some ⟨"WTR_078"⟩
  | "XXX009" => some ⟨"WTR_225"⟩
  -- Tales of Aria event and promotional printings.
  | "FAB047" => some ⟨"ELE_082_R"⟩
  | "FAB048" => some ⟨"ELE_200_B"⟩
  | "FAB049" => some ⟨"ELE_203"⟩
  | "FAB050" => some ⟨"ELE_213"⟩
  | "FAB051" => some ⟨"ELE_224"⟩
  | "FAB052" => some ⟨"ELE_115"⟩
  | "FAB053" => some ⟨"ELE_144"⟩
  | "FAB054" => some ⟨"ELE_173"⟩
  | "HER042" => some ⟨"ELE_001"⟩
  | "HER043" => some ⟨"ELE_031"⟩
  | "HER044" => some ⟨"ELE_062"⟩
  | "HER045" => some ⟨"ELE_002"⟩
  | "HER046" => some ⟨"ELE_032"⟩
  | "HER047" => some ⟨"ELE_063"⟩
  | "HER048" => some ⟨"ELE_001"⟩
  | "HER049" => some ⟨"ELE_031"⟩
  | "HER050" => some ⟨"ELE_062"⟩
  | "LGS063" => some ⟨"ELE_143_B"⟩
  | "LGS064" => some ⟨"ELE_172_B"⟩
  | "LGS065" => some ⟨"ELE_201_B"⟩
  | "LGS066" => some ⟨"ELE_202"⟩
  | "LGS067" => some ⟨"ELE_033"⟩
  | "LGS068" => some ⟨"ELE_222"⟩
  | "LGS069" => some ⟨"ELE_134_R"⟩
  | "LGS070" => some ⟨"ELE_135_Y"⟩
  | "LGS071" => some ⟨"ELE_136_B"⟩
  | "LGS072" => some ⟨"ELE_166_R"⟩
  | "LGS073" => some ⟨"ELE_167_Y"⟩
  | "LGS074" => some ⟨"ELE_168_B"⟩
  | "LGS075" => some ⟨"ELE_180_R"⟩
  | "LGS076" => some ⟨"ELE_181_Y"⟩
  | "LGS077" => some ⟨"ELE_182_B"⟩
  | "LGS078" => some ⟨"ELE_028_R"⟩
  | "XXX011" => some ⟨"ELE_062"⟩
  | "XXX012" => some ⟨"ELE_063"⟩
  -- Everfest event and promotional printings.
  | "FAB055" => some ⟨"CRU_197"⟩
  | "FAB056" => some ⟨"EVR_195"⟩
  | "FAB057" => some ⟨"EVR_063_R"⟩
  | "FAB058" => some ⟨"EVR_173_R"⟩
  | "FAB059" => some ⟨"EVR_174_Y"⟩
  | "FAB060" => some ⟨"EVR_175_B"⟩
  | "FAB061" => some ⟨"WTR_040"⟩
  | "FAB062" => some ⟨"WTR_115"⟩
  | "FAB063" => some ⟨"WTR_152"⟩
  | "FAB064" => some ⟨"WTR_153"⟩
  | "FAB065" => some ⟨"WTR_154"⟩
  | "FAB066" => some ⟨"ARC_151"⟩
  | "FAB067" => some ⟨"ARC_154"⟩
  | "FAB068" => some ⟨"ARC_155"⟩
  | "FAB069" => some ⟨"ARC_156"⟩
  | "FAB070" => some ⟨"ARC_157"⟩
  | "FAB071" => some ⟨"ARC_158"⟩
  | "FAB072" => some ⟨"MON_188"⟩
  | "FAB073" => some ⟨"CRU_081"⟩
  | "FAB074" => some ⟨"CRU_179"⟩
  | "FAB075" => some ⟨"ELE_034"⟩
  | "FAB076" => some ⟨"EVR_020"⟩
  | "FAB077" => some ⟨"EVR_086"⟩
  | "FAB078" => some ⟨"EVR_018"⟩
  | "HER051" => some ⟨"EVR_019"⟩
  | "HER052" => some ⟨"EVR_120"⟩
  | "HER053" => some ⟨"EVR_085"⟩
  | "HER054" => some ⟨"WTR_002"⟩
  | "HER055" => some ⟨"WTR_039"⟩
  | "HER056" => some ⟨"WTR_077"⟩
  | "HER057" => some ⟨"WTR_114"⟩
  | "LGS079" => some ⟨"ELE_073_R"⟩
  | "LGS080" => some ⟨"ELE_103_R"⟩
  | "LGS081" => some ⟨"ELE_104_Y"⟩
  | "LGS082" => some ⟨"ELE_105_B"⟩
  | "LGS083" => some ⟨"WTR_224_Y"⟩
  | "LGS084" => some ⟨"EVR_161_R"⟩
  | "LGS085" => some ⟨"EVR_162_Y"⟩
  | "LGS086" => some ⟨"EVR_163_B"⟩
  | "LGS087" => some ⟨"EVR_027_R"⟩
  | "LGS088" => some ⟨"EVR_028_Y"⟩
  | "LGS089" => some ⟨"EVR_029_B"⟩
  | "LGS090" => some ⟨"EVR_125_R"⟩
  | "LGS091" => some ⟨"EVR_126_Y"⟩
  | "LGS092" => some ⟨"EVR_127_B"⟩
  | "LGS093" => some ⟨"EVR_141_B"⟩
  | "LGS094" => some ⟨"EVR_142_B"⟩
  | "LGS095" => some ⟨"EVR_143_B"⟩
  | "LGS096" => some ⟨"EVR_091_R"⟩
  | "LGS097" => some ⟨"EVR_092_Y"⟩
  | "LGS098" => some ⟨"EVR_093_B"⟩
  -- Mask of Momentum has a Japanese-only printing in Part the Mistveil.
  | "MST239" | "JA_MST239" => some ⟨"WTR_079"⟩
  | number => CRU.Meta.printingCardId? number <|> MON.Meta.printingCardId? number <|> ELE.Meta.printingCardId? number
      <|> EVR.Meta.printingCardId? number <|> historyPack1CardId? number <|> RVD.Meta.printingCardId? number
      <|> UPR.Meta.printingCardId? number
      <|> DYN.Meta.printingCardId? number <|> historyPack2CardId? number <|> historyPack1BlitzCardId? number
      <|> OUT.Meta.printingCardId? number <|> DTD.Meta.printingCardId? number
      <|> TCC.Meta.printingCardId? number <|> EVO.Meta.printingCardId? number <|> HVY.Meta.printingCardId? number <|> MST.Meta.printingCardId? number <|> FST.Meta.printingCardId? number <|> ROS.Meta.printingCardId? number <|> HNT.Meta.printingCardId? number
    <|> SEA.Meta.printingCardId? number <|> MPG.Meta.printingCardId? number
    <|> SUP.Meta.printingCardId? number <|> PEN.Meta.printingCardId? number
    <|> OMN.Meta.printingCardId? number <|> MPW.Meta.printingCardId? number
    <|> IAR.Meta.printingCardId? number <|> MPA.Meta.printingCardId? number

end FabCards

end
