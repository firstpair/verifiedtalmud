import VerifiedTalmud.Catalog
/-! 3:8:1. The flag says whether hewn for it. Permitted. -/
namespace Talmud.ThreeKindsOfStone
open Catalog

def words : List String := ["משנה:", "שְׁלשָׁה", "אֲבָנִים", "הֵן.", "אֶבֶן", "שֶׁחֲצָבָהּ", "מִתְּחִלָּה", "לַבִּימוֹס", "הֲרֵי", "זוֹ", "אֲסוּרָה.", "סִיֵיד", "וְכִיְּירָהּ", "לְשֵׁם", "עֲבוֹדָה", "זָרָה", "וְחִידֵּשׁ", "נוֹטֵל", "מַה", "שֶּׁחִידֵּשׁ.", "הֶעֱמִיד", "עָלֶיהָ", "עֲבוֹדָה", "זָרָה", "וְסִלְּקָהּ", "הֲרֵי", "זוֹ", "מוּתֶּרֶת."]

abbrev forbidden4245 (hewn : Bool) : Bool := hewn

theorem textualCase  :
    ((words.drop 4).take 7 = ["אֶבֶן", "שֶׁחֲצָבָהּ", "מִתְּחִלָּה", "לַבִּימוֹס", "הֲרֵי", "זוֹ", "אֲסוּרָה."]) ∧
    (forbidden4245 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 8 = ["הֶעֱמִיד", "עָלֶיהָ", "עֲבוֹדָה", "זָרָה", "וְסִלְּקָהּ", "הֲרֵי", "זוֹ", "מוּתֶּרֶת."]) ∧
    (forbidden4245 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeKindsOfStone
