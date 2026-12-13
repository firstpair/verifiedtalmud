import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 140b:16. Rav Yehuda reports Rav’s hypothetical fall test for the bird sitting between branches.
MODEL: Idealize the occupied nest as a closed interval under a fixed vertical projection. Endpoints mean actual contact. Do not decide cases involving hovering.
-/
namespace Talmud.BranchFallProjection
open Catalog

def test (v w : Person) (l r x : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (l≤x ∧ x≤r)

theorem criterion (l r x k : Nat) (q : test «rav-yehudah-b-yechezkel» «rav» l r x) :
    test «rav-yehudah-b-yechezkel» «rav» l r (x+k) ↔ k≤r-x := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (l r x y z : Nat) (h : test «rav-yehudah-b-yechezkel» «rav» l r x) (q : test «rav-yehudah-b-yechezkel» «rav» l r z) (i : x≤y) (j : y≤z) :
    test «rav-yehudah-b-yechezkel» «rav» l r y ∧ z-x≤r-l := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.BranchFallProjection
