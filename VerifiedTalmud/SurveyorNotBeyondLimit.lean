import VerifiedTalmud.Catalog
/-! 58a:1. The flag says whether he goes beyond the limit. The limit. -/
namespace Talmud.SurveyorNotBeyondLimit
open Catalog

def words : List String := ["ובלבד", "שלא", "יצא", "חוץ", "לתחום"]

abbrev allowed3335 (beyond : Bool) : Bool := !beyond

theorem textualCase  :
    ((words.drop 0).take 3 = ["ובלבד", "שלא", "יצא"]) ∧
    (allowed3335 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["חוץ", "לתחום"]) ∧
    (allowed3335 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SurveyorNotBeyondLimit
