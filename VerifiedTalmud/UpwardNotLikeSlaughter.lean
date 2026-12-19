import VerifiedTalmud.Catalog
/-! 30b:7. The flag says whether downward. Still forbidden. -/
namespace Talmud.UpwardNotLikeSlaughter
open Catalog

def words : List String := ["אי", "ממתני'", "ה\"א", "ה\"מ", "מלמטה", "למעלה", "דלא", "קעביד", "כדרך", "שחיטה", "אבל", "מלמעלה", "למטה", "דקעביד", "כדרך", "שחיטה", "אימא", "שפיר", "דמי", "קמ\"ל"]

abbrev permitted3697 (downward : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 3).take 7 = ["ה\"מ", "מלמטה", "למעלה", "דלא", "קעביד", "כדרך", "שחיטה"]) ∧
    (permitted3697 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 10 = ["אבל", "מלמעלה", "למטה", "דקעביד", "כדרך", "שחיטה", "אימא", "שפיר", "דמי", "קמ\"ל"]) ∧
    (permitted3697 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpwardNotLikeSlaughter
