import VerifiedTalmud.Catalog
/-! 23a:12. Use the definitional clauses following the introductory question. The first occurrence of each term appears in the question. The size terms mark the starts of the two descriptions. The legal disagreement about practice is not resolved here. -/
namespace Talmud.TheTwoGroomingTermsInTheBaraita
open Catalog

def words : List String := ["ומקרדין", "את", "הבהמה", "ביו\"ט:", "תנו", "רבנן", "איזהו", "קרוד", "ואיזהו", "קרצוף", "קרוד", "קטנים", "ועושין", "חבורה", "קרצוף", "גדולים", "ואין", "עושין", "חבורה"]

abbrev description76 (term : String) := (words.drop (words.idxOf term + 1)).take 3

theorem textualCase  :
    ((words.drop 10).take 4 = ["קרוד", "קטנים", "ועושין", "חבורה"] ∧
     (words.drop 14).take 5 = ["קרצוף", "גדולים", "ואין", "עושין", "חבורה"]) ∧
    ((words.drop (words.idxOf "קרוד" + 3)).take 2 = ["קרוד","קטנים"] ∧ words.reverse.take 5 = ["חבורה","עושין","ואין","גדולים","קרצוף"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["קטנים", "ועושין", "חבורה"] ∧
     (words.drop 15).take 4 = ["גדולים", "ואין", "עושין", "חבורה"]) ∧
    ((description76 "קטנים").take 2 = ["ועושין","חבורה"] ∧ description76 "גדולים" = ["ואין","עושין","חבורה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoGroomingTermsInTheBaraita
