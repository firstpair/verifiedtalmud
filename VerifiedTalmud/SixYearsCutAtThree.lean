import VerifiedTalmud.Catalog
/-! 63a:3. Six years were agreed and three had passed. Rava is the father who sent him to Rav Yosef. Father and son were both caught up in the quarrel, so neither ate the final meal before Yom Kippur. -/
namespace Talmud.SixYearsCutAtThree
open Catalog

def words : List String := ["רב", "יוסף", "בריה", "דרבא", "שדריה", "אבוהי", "לבי", "רב", "לקמיה", "דרב", "יוסף", "פסקו", "ליה", "שית", "שני", "כי", "הוה", "תלת", "שני", "מטא", "מעלי", "יומא", "דכפורי", "אמר", "איזיל", "ואיחזינהו", "לאינשי", "ביתי", "שמע", "אבוהי", "שקל", "מנא", "ונפק", "לאפיה", "אמר", "ליה", "זונתך", "נזכרת", "איכא", "דאמרי", "אמר", "ליה", "יונתך", "נזכרת", "איטרוד", "לא", "מר", "איפסיק", "ולא", "מר", "איפסיק:"]

abbrev remaining (agreed passed : Nat) : Nat := agreed - passed
abbrev mealsMissed (quarrelled : Bool) (people : Nat) : Nat := if quarrelled then people else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-rava» then decide ((words.drop 0).take 4 = ["רב", "יוסף", "בריה", "דרבא"]) else
  if p = «rava» then decide ((words.drop 2).take 4 = ["בריה", "דרבא", "שדריה", "אבוהי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["לקמיה", "דרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 8 = ["פסקו", "ליה", "שית", "שני", "כי", "הוה", "תלת", "שני"]) ∧
    (remaining 6 3 = 3 ∧ remaining 6 3 < 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-rava» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 45).take 6 = ["לא", "מר", "איפסיק", "ולא", "מר", "איפסיק:"]) ∧
    (mealsMissed true 2 = 2 ∧ mealsMissed false 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixYearsCutAtThree
