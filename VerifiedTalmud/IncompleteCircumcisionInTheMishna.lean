import VerifiedTalmud.Catalog
/-! 137b:1. For the Mishnah’s assessment of completion, omission has the same outcome as absence of the first act. In the two-requirement model both conditions are necessary. -/
namespace Talmud.IncompleteCircumcisionInTheMishna
open Catalog

def words : List String := ["מל", "ולא", "פרע", "את", "המילה", "כאילו", "לא", "מל:"]

abbrev complete195 (first second : Bool) := first && second

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["מל", "ולא", "פרע", "את", "המילה", "כאילו", "לא", "מל:"]) ∧
    (complete195 true false = complete195 false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 0).take 8 = ["מל", "ולא", "פרע", "את", "המילה", "כאילו", "לא", "מל:"]) ∧
    (complete195 a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IncompleteCircumcisionInTheMishna
