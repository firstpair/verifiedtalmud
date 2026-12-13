import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 80b:14-17. The answer invokes Rabbah bar Rav Huna’s report of ten cedar kinds to distinguish regrowth from nonrenewal.
MODEL: Partition the reported kinds into regrowing and nonregrowing kinds. The two examples require both classes to occur but do not give their individual sizes.
-/
namespace Talmud.CedarSpeciesResolution
open Catalog

def test (v : Person) (r n : Nat) := v=«rabbah-b-rav-huna» ∧ (r+n=10 ∧ 0<r ∧ 0<n)

theorem criterion (r n : Nat) (q : test «rabbah-b-rav-huna» r n) :
    r≤9 ∧ n≤9 ∧ (r=9 ↔ n=1) := by
  simp [test] at * <;> grind

theorem boundary (r n x y : Nat) (q : test «rabbah-b-rav-huna» r n) (h : test «rabbah-b-rav-huna» x y) :
    (x>r ↔ y<n) ∧ test «rabbah-b-rav-huna» 1 9 ∧ test «rabbah-b-rav-huna» 9 1 := by
  simp [test] at * <;> grind

end Talmud.CedarSpeciesResolution
