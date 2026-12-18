import VerifiedTalmud.Catalog
/-! 4:3:1. The flag says whether Temple property is involved. “His neighbor’s bull.” -/
namespace Talmud.NeighborsBullNotTemples
open Catalog

def words : List String := ["משנה:", "שׁוֹר", "שֶׁל", "יִשְׂרָאֵל", "שֶׁנָּגַח", "שׁוֹר", "שֶׁל", "הֶקְדֵּשׁ", "וְשֶׁל", "הֶקְדֵּשׁ", "שֶׁנָּגַח", "לְשׁוֹר", "שֶׁלְּישְׂרָאֵל", "פָּטוּר", "שֶׁנֶּאֱמַר", "שׁוֹר", "רֵעֵהוּ", "וְלֹא", "שׁוֹר", "הֶקְדֵּשׁ.", "שׁוֹר", "שֶׁל", "יִשְׂרָאֵל", "שֶׁנָּגַח", "לְשׁוֹר", "שֶׁל", "נָכְרִי", "פָּטוּר", "וְשֶׁלַּנָּל", "נָכְרִי", "שֶׁנָּגַח", "לְשׁוֹר", "שֶׁל", "יִשְׂרָאֵל", "בֵּין", "תָּם", "בֵּין", "מוּעָד", "מְשַׁלֵּם", "נזֶק", "שָׁלֵם."]

abbrev liable3132 (temple : Bool) : Bool := !temple

theorem textualCase  :
    ((words.drop 1).take 7 = ["שׁוֹר", "שֶׁל", "יִשְׂרָאֵל", "שֶׁנָּגַח", "שׁוֹר", "שֶׁל", "הֶקְדֵּשׁ"]) ∧
    (liable3132 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["פָּטוּר", "שֶׁנֶּאֱמַר", "שׁוֹר", "רֵעֵהוּ", "וְלֹא", "שׁוֹר", "הֶקְדֵּשׁ."]) ∧
    (liable3132 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeighborsBullNotTemples
