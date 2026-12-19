import VerifiedTalmud.Catalog
/-! 24a:5. Asked. Only that. -/
namespace Talmud.LeftoverByBurning
open Catalog

def words : List String := ["אי", "מה", "כאן", "בשריפה", "אף", "כל", "איסורין", "שבתורה", "בשריפה", "אמר", "קרא", "ושרפת", "את", "הנותר", "נותר", "בשריפה", "ואין", "כל", "איסורין", "שבתורה", "בשריפה"]

abbrev allBurned5032 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 5 = ["אף", "כל", "איסורין", "שבתורה", "בשריפה"]) ∧
    (allBurned5032 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["נותר", "בשריפה", "ואין", "כל", "איסורין", "שבתורה", "בשריפה"]) ∧
    (allBurned5032 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftoverByBurning
