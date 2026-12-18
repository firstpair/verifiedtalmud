import VerifiedTalmud.Catalog
/-! 26a:1. The flag says whether the fat covers the cut. Respect toward the Most High. -/
namespace Talmud.FatOverTheSlaughterCut
open Catalog

def words : List String := ["למאי", "אתא", "לכדתניא", "כיצד", "היה", "עושה", "נותן", "את", "הפדר", "אבית", "השחיטה", "ומעלהו", "וזה", "הוא", "דרך", "כבוד", "של", "מעלה"]

abbrev respectful3379 (fatOnCut : Bool) : Bool := fatOnCut

theorem textualCase  :
    ((words.drop 6).take 6 = ["נותן", "את", "הפדר", "אבית", "השחיטה", "ומעלהו"]) ∧
    (respectful3379 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["וזה", "הוא", "דרך", "כבוד", "של", "מעלה"]) ∧
    (respectful3379 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatOverTheSlaughterCut
