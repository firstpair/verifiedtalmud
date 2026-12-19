import VerifiedTalmud.Catalog
/-! 55a:1. Liable. Liable. -/
namespace Talmud.BestialityBothWays
open Catalog

def words : List String := ["הבא", "על", "הבהמה", "בין", "כדרכה", "בין", "שלא", "כדרכה", "והאשה", "המביאה", "את", "הבהמה", "עליה", "בין", "כדרכה", "בין", "שלא", "כדרכה", "חייב"]

abbrev liable5317 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["הבא", "על", "הבהמה", "בין", "כדרכה", "בין", "שלא", "כדרכה"]) ∧
    (liable5317 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["והאשה", "המביאה", "את", "הבהמה", "עליה"]) ∧
    (liable5317 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BestialityBothWays
