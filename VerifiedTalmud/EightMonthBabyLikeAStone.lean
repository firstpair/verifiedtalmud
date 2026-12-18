import VerifiedTalmud.Catalog
/-! 135a:5. The flag says whether it was born at eight months. Yes, due to danger. -/
namespace Talmud.EightMonthBabyLikeAStone
open Catalog

def words : List String := ["בן", "שמונה", "הרי", "הוא", "כאבן", "ואסור", "לטלטלו", "אבל", "אמו", "שוחה", "ומניקתו", "מפני", "הסכנה"]

abbrev mayMove3113 (eightMonth : Bool) : Bool := !eightMonth

theorem textualCase  :
    ((words.drop 0).take 7 = ["בן", "שמונה", "הרי", "הוא", "כאבן", "ואסור", "לטלטלו"]) ∧
    (mayMove3113 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["אבל", "אמו", "שוחה", "ומניקתו", "מפני", "הסכנה"]) ∧
    (mayMove3113 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightMonthBabyLikeAStone
