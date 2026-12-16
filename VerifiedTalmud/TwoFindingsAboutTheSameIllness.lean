import VerifiedTalmud.Catalog
/-! 7:4:2. For the condition on the divorce the first finding treats the death as due to that illness. The hazelnuts case retains the same final phrase while negating the attribution. These are the legal classifications in this passage. -/
namespace Talmud.TwoFindingsAboutTheSameIllness
open Catalog

def words : List String := ["הלכה:", "הֲרֵי", "זֶה", "גִּיטֵּיךְ", "מֵהַיּוֹם", "כול׳", ".", "אָכַל", "גְּרִיסִין", "לְגַסָּה", "כְּמִי", "שֶׁמֵּת", "מֵאוֹתוֹ", "חוֹלִי.", "פּוּנְדֻּקָּאוֹת", "עַצְמָן", "וְלֹא", "עָמַד", "כְּמִי", "שֶׁלֹּא", "מֵת", "מֵאוֹתוֹ", "חוֹלִי."]

abbrev groats378 := (words.drop 10).take 4
abbrev nuts378 := words.drop 18

theorem textualCase  :
    ((words.drop 7).take 7 = ["אָכַל", "גְּרִיסִין", "לְגַסָּה", "כְּמִי", "שֶׁמֵּת", "מֵאוֹתוֹ", "חוֹלִי."]) ∧
    (groats378 = ["כְּמִי","שֶׁמֵּת","מֵאוֹתוֹ","חוֹלִי."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 9 = ["פּוּנְדֻּקָּאוֹת", "עַצְמָן", "וְלֹא", "עָמַד", "כְּמִי", "שֶׁלֹּא", "מֵת", "מֵאוֹתוֹ", "חוֹלִי."]) ∧
    (nuts378.take 3 = ["כְּמִי","שֶׁלֹּא","מֵת"] ∧ nuts378.drop 3 = groats378.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoFindingsAboutTheSameIllness
