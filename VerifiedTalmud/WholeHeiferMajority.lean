import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 11a:15-16. Rabbah bar Rav Sheila argues from the requirement to preserve the whole red heifer and the relevance of disqualifying defects.
MODEL: Model the proposed proof assuming dissection would violate wholeness and the only alternative warrant is majority reliance. Keep the possible irrelevance objection visible.
-/
namespace Talmud.WholeHeiferMajority
open Catalog

def test (v : Person) (w d i r : Prop) := v=«rabba-bar-sheila» ∧ ((w → ¬i) ∧ (d → i ∨ r))

theorem criterion (w d i r : Prop) (q : test «rabba-bar-sheila» w d i r) (h : w) (k : d) :
    r ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (w d i : Prop) :
    test «rabba-bar-sheila» w d i False ↔ (i ∧ ¬w ∨ ¬i ∧ ¬d) := by
  simp [test] at * <;> grind

end Talmud.WholeHeiferMajority
