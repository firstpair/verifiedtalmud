import VerifiedTalmud.Catalog
/-! 26a:18. Passing over. Immersed. -/
namespace Talmud.PassingOverCourtyardPurity
open Catalog

def words : List String := ["מתני׳", "כיצד", "מעבירין", "על", "טהרת", "עזרה", "מטבילין", "את", "הכלים", "שהיו", "במקדש", "ואומרין", "להם", "הזהרו"]

abbrev immerse4722 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["כיצד", "מעבירין", "על", "טהרת", "עזרה"]) ∧
    (immerse4722 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["מטבילין", "את", "הכלים", "שהיו", "במקדש"]) ∧
    (immerse4722 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassingOverCourtyardPurity
