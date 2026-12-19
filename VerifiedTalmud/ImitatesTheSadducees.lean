import VerifiedTalmud.Catalog
/-! 41b:1. Forbidden. The Sadducees. -/
namespace Talmud.ImitatesTheSadducees
open Catalog

def words : List String := ["יחקה", "את", "הצדוקים:"]

abbrev forbidden3539 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["יחקה"]) ∧
    (forbidden3539 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["את", "הצדוקים:"]) ∧
    (forbidden3539 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImitatesTheSadducees
