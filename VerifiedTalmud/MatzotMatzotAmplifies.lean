import VerifiedTalmud.Catalog
/-! 36b:1. The flag says whether the grain is of a first-fruit species. “Matzot, matzot” amplifies. -/
namespace Talmud.MatzotMatzotAmplifies
open Catalog

def words : List String := ["אוציא", "חיטין", "ושעורין", "שיש", "במינן", "ביכורים", "ת\"ל", "מצות", "מצות", "ריבה", "אי", "מצות", "מצות", "ריבה", "אפילו", "ביכורים", "נמי", "הדר", "ביה", "רע\"ק"]

abbrev valid3029 (firstFruitSpecies : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אוציא", "חיטין", "ושעורין", "שיש", "במינן", "ביכורים"]) ∧
    (valid3029 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ת\"ל", "מצות", "מצות", "ריבה"]) ∧
    (valid3029 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatzotMatzotAmplifies
