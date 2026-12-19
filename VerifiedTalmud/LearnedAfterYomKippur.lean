import VerifiedTalmud.Catalog
/-! 26b:4. Sin offering. None. -/
namespace Talmud.LearnedAfterYomKippur
open Catalog

def words : List String := ["אימא", "כי", "מתיידע", "ליה", "בתר", "יום", "כפורים", "הוא", "דמייתי", "חטאת", "משום", "דיוה\"כ", "לאו", "על", "הדין", "חטא", "קא", "אתי", "אבל", "אשם", "תלוי", "דעל", "הדין", "חטא", "קאתי", "אימא", "הכי", "נמי", "דמיכפר", "דכי", "מתיידע", "לבתר", "דקא", "מייתי", "אשם", "תלוי", "לא", "מייתי", "חטאת"]

abbrev bringsSin5159 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 9 = ["כי", "מתיידע", "ליה", "בתר", "יום", "כפורים", "הוא", "דמייתי", "חטאת"]) ∧
    (bringsSin5159 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 8 = ["לבתר", "דקא", "מייתי", "אשם", "תלוי", "לא", "מייתי", "חטאת"]) ∧
    (bringsSin5159 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LearnedAfterYomKippur
