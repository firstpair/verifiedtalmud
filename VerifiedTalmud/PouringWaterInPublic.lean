import VerifiedTalmud.Catalog
/-! 3:3:1. Liable. Liable. -/
namespace Talmud.PouringWaterInPublic
open Catalog

def words : List String := ["משנה:", "הַשּׁוֹפֵךְ", "מַיִם", "בִּרְשׁוּת", "הָרַבִּים", "וְהוּזַּק", "בָּהֶן", "אַחֵר", "חַיָיב", "בְּנִזְקוֹ.", "הַמַּצְנִיעַ", "אֶת", "הַקּוֹץ", "וְאֶת", "הַזְּכוּכִית", "וְהַגּוֹדֵר", "אֶת", "גְּדֵירוֹ", "בַּקּוֹצִים", "וְגָדֵר", "שֶׁנָּפַל", "לִרְשׁוּת", "הָרַבִּים", "וְהוּזְּקוּ", "בָהֶן", "אֲחֵרִים", "חַיָיב", "בְּנִזְקוֹ."]

abbrev liable3899 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 9 = ["הַשּׁוֹפֵךְ", "מַיִם", "בִּרְשׁוּת", "הָרַבִּים", "וְהוּזַּק", "בָּהֶן", "אַחֵר", "חַיָיב", "בְּנִזְקוֹ."]) ∧
    (liable3899 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["הַמַּצְנִיעַ", "אֶת", "הַקּוֹץ", "וְאֶת", "הַזְּכוּכִית"]) ∧
    (liable3899 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PouringWaterInPublic
