import VerifiedTalmud.Catalog
/-! 47b:6. Not possible otherwise. It is impossible. -/
namespace Talmud.FleshDecomposition
open Catalog

def words : List String := ["אי", "הכי", "למה", "לי", "עיכול", "בשר", "משום", "דלא", "אפשר"]

abbrev possible3545 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["אי", "הכי", "למה", "לי", "עיכול", "בשר"]) ∧
    (possible3545 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["משום", "דלא", "אפשר"]) ∧
    (possible3545 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FleshDecomposition
