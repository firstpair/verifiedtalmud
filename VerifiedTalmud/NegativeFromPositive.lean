import VerifiedTalmud.Catalog
/-! 56b:8. Status. Positive. -/
namespace Talmud.NegativeFromPositive
open Catalog

def words : List String := ["ולאו", "הבא", "מכלל", "עשה", "עשה"]

abbrev positive4544 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולאו", "הבא", "מכלל", "עשה"]) ∧
    (positive4544 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["עשה"]) ∧
    (positive4544 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NegativeFromPositive
