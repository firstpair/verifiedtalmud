import VerifiedTalmud.Catalog
/-! 36b:12. Yes. No dayyo. -/
namespace Talmud.DayyoNotFromMishna
open Catalog

def words : List String := ["אדרבה", "ליתא", "לדאיו", "ממתניתין"]

abbrev dayyo5667 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["אדרבה"]) ∧
    (dayyo5667 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["ליתא", "לדאיו", "ממתניתין"]) ∧
    (dayyo5667 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DayyoNotFromMishna
