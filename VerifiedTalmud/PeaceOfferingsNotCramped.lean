import VerifiedTalmud.Catalog
/-! 58a:8. Cramped. Also taught. -/
namespace Talmud.PeaceOfferingsNotCramped
open Catalog

def words : List String := ["ואידך", "איצטריך", "ס\"ד", "אמינא", "עולה", "הוא", "דדחיק", "ליה", "מקום", "אבל", "שלמים", "דלא", "דחיק", "ליה", "מקום", "אימא", "לא", "קמ\"ל"]

abbrev needed3894 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["עולה", "הוא", "דדחיק", "ליה", "מקום"]) ∧
    (needed3894 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 9 = ["אבל", "שלמים", "דלא", "דחיק", "ליה", "מקום", "אימא", "לא", "קמ\"ל"]) ∧
    (needed3894 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeaceOfferingsNotCramped
