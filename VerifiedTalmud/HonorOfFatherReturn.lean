import VerifiedTalmud.Catalog
/-! 94b:9. Return. Acts as your people. -/
namespace Talmud.HonorOfFatherReturn
open Catalog

def words : List String := ["ומפני", "כבוד", "אביהם", "חייבין", "להחזיר", "אקרי", "כאן", "(שמות", "כב,", "כז)", "ונשיא", "בעמך", "לא", "תאור", "בעושה", "מעשה", "עמך"]

abbrev returns5409 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ומפני", "כבוד", "אביהם", "חייבין", "להחזיר"]) ∧
    (returns5409 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["בעושה", "מעשה", "עמך"]) ∧
    (returns5409 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HonorOfFatherReturn
