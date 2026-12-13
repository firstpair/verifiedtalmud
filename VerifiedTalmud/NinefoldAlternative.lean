import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 67b:7-11. The challenge to Rava tests a compressed wording that could suggest nine animals per theft instead of differentiated rates.
MODEL: Count qualifying instances additively. Compare only the hypothetical reading with the stated rates.
-/
namespace Talmud.NinefoldAlternative
open Catalog

def test (v : Person) (ox sheep : Nat) := if v=«rava» then 5*ox+4*sheep else 0

theorem excess (a b : Nat) :
    9*(a+b)-test «rava» a b=test «rava» b a ∧ (9*(a+b)=test «rava» a b ↔ a+b=0) := by
  simp [test] at * <;> omega

theorem recover (a b n : Nat) (h : a+b=n) :
    test «rava» a b-4*n=a ∧ 5*n-test «rava» a b=b := by
  simp [test] at * <;> omega

end Talmud.NinefoldAlternative
