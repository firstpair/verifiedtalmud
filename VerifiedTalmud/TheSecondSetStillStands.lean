import VerifiedTalmud.Catalog
/-! 37b:1. Continue the objection from 37a. Compare availability before and after the first set refuses while holding the second set’s availability fixed. Under the question’s premise that both sets are competent, the first refusal leaves testimony available and the second eliminates it. This is the difficulty before the answer. -/
namespace Talmud.TheSecondSetStillStands
open Catalog

def words : List String := ["הא", "קיימא", "שניה"]

abbrev evidence272 (first second : Bool) := first || second

theorem textualCase (s : Bool) :
    ((words.drop 0).take 3 = ["הא", "קיימא", "שניה"]) ∧
    (evidence272 true s ≠ evidence272 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 0).take 3 = ["הא", "קיימא", "שניה"]) ∧
    (evidence272 true true = evidence272 false true ∧ evidence272 false true ≠ evidence272 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSecondSetStillStands
