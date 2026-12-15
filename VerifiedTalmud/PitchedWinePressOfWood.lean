import VerifiedTalmud.Catalog
/-! 5:14:1. Materials 0 stone, 1 wood, 2 pottery; remedies 1 wipe dry, 2 peel off the pitch, 3 none. Stone is wiped; for wood Rebbi says wipe, the Sages say peel. Even after the pitch is peeled a pottery press stays forbidden. -/
namespace Talmud.PitchedWinePressOfWood
open Catalog

def words : List String := ["משנה:", "גַּת", "שֶׁל", "אֶבֶן", "שֶׁזִּפְּתְּתָהּ", "גּוֹי", "מְנַגְּבָהּ", "וְהִיא", "טְהוֹרָה.", "וְשֶׁל", "עֵץ", "רִבִּי", "אוֹמֵר", "יְנַגֵּב.", "וַחֲכָמִים", "אוֹמְרִים", "יִקְלוֹף", "אֶת", "הַזֶּפֶת.", "וְשֶׁל", "חֶרֶס", "אַף", "עַל", "פִּי", "שֶׁקָּלַף", "אֶת", "הַזֶּפֶת", "הֲרֵי", "זוֹ", "אֲסוּרָה:"]

abbrev cleansing (material : Nat) (sagesView : Bool) : Nat := if material = 0 then 1 else if material = 1 then (if sagesView then 2 else 1) else 3
abbrev usable (material : Nat) : Bool := material != 2

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 11).take 1 = ["רִבִּי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 9 = ["וְשֶׁל", "עֵץ", "רִבִּי", "אוֹמֵר", "יְנַגֵּב.", "וַחֲכָמִים", "אוֹמְרִים", "יִקְלוֹף", "אֶת"]) ∧
    (cleansing 0 true = 1 ∧ cleansing 1 false = 1 ∧ cleansing 1 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 21).take 9 = ["אַף", "עַל", "פִּי", "שֶׁקָּלַף", "אֶת", "הַזֶּפֶת", "הֲרֵי", "זוֹ", "אֲסוּרָה:"]) ∧
    (usable 2 = false ∧ usable 1 = true ∧ cleansing 2 false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitchedWinePressOfWood
