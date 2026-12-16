import VerifiedTalmud.Catalog
/-! 48a:13. Both cases involve making an opening. Rava answers on 48b that only the shirt opening is part of the fabric itself. Holding the act of opening fixed, the test for completing the article depends on whether the closure is integral. -/
namespace Talmud.TheStopperAndTheShirtOpening
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "כהנא"]

abbrev finish255 (integral opening : Bool) := integral && opening

theorem textualCase  :
    ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "כהנא"]) ∧
    (finish255 true true ≠ finish255 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "כהנא"]) ∧
    (finish255 i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheStopperAndTheShirtOpening
