import VerifiedTalmud.Catalog
/-! 17b:1. The flag says whether he taught others. None. -/
namespace Talmud.TeacherHasNoMeasure
open Catalog

def words : List String := ["אבל", "למאן", "דמתני", "לית", "ליה", "שיעורא:"]

abbrev limited3348 (taught : Bool) : Bool := !taught

theorem textualCase  :
    ((words.drop 0).take 3 = ["אבל", "למאן", "דמתני"]) ∧
    (limited3348 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["לית", "ליה", "שיעורא:"]) ∧
    (limited3348 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeacherHasNoMeasure
