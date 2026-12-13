import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:1:9. Rav Hisda reconciles opposing rulings by whether most people locally preserve the berries.
MODEL: Count keepers and others separately, using a strict local majority.
-/
namespace Talmud.BerryKeepingMajority
open Catalog

def test (v : Person) (k o : Nat) := v=«rav-chisda» ∧ (o<k)

theorem criterion (k o a b : Nat) (q : test «rav-chisda» k o) (r : test «rav-chisda» a b) :
    test «rav-chisda» (k+a) (o+b) ∧ ¬test «rav-chisda» (o+b) (k+a) := by
  simp [test] at * <;> grind

theorem boundary (k o n : Nat) (q : test «rav-chisda» k o) :
    test «rav-chisda» k (o+n) ↔ n<k-o := by
  simp [test] at * <;> grind

end Talmud.BerryKeepingMajority
