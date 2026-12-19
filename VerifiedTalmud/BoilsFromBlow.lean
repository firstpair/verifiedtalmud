import VerifiedTalmud.Catalog
/-! 8:2:1. The flag says whether from blow. Exempt. -/
namespace Talmud.BoilsFromBlow
open Catalog

def words : List String := ["משנה:", "רִיפּוּי", "הִכָּהוּ", "חַיָיב", "לְרַפּוֹתוֹ.", "עָלוּ", "בוֹ", "צְמָחִים", "אִם", "מַחֲמַת", "הַמַּכָּה", "חַיָיב", "שֶׁלֹּא", "מַחֲמַת", "הַמַּכָּה", "פָּטוּר.", "חָיְיתָה", "וְנִסְתְּרָה", "חָיְיתָה", "וְנִסְתְּרָה", "חַיָיב", "לְרַפּוֹתוֹ.", "חָיְיתָה", "כָּל", "צָרְכָּהּ", "אֵינוֹ", "חַיָיב", "לְרַפּוֹתוֹ."]

abbrev heal5702 (fromBlow : Bool) : Bool := fromBlow

theorem textualCase  :
    ((words.drop 5).take 7 = ["עָלוּ", "בוֹ", "צְמָחִים", "אִם", "מַחֲמַת", "הַמַּכָּה", "חַיָיב"]) ∧
    (heal5702 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["שֶׁלֹּא", "מַחֲמַת", "הַמַּכָּה", "פָּטוּר."]) ∧
    (heal5702 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoilsFromBlow
