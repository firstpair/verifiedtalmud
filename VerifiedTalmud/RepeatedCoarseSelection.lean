import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 4:1:4. Repeated selection of the coarsest remaining class would eventually clear the field.
MODEL: Count nonempty size classes and remove one entire current top class per pass.
-/
namespace Talmud.RepeatedCoarseSelection
open Catalog

def test (n k r : Nat) := r=n-k

theorem criterion (n k r : Nat) (q : test n k r) :
    (r=0 ↔ n≤k) ∧ r+k≥n := by
  simp [test] at * <;> grind

theorem boundary (n k r j : Nat) (q : test n k r) :
    test n (k+j) (r-j) := by
  simp [test] at * <;> grind

end Talmud.RepeatedCoarseSelection
