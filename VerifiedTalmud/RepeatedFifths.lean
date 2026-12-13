import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 108a:9-11. Rava’s plural fifths resolve the proposed restriction to one surcharge per principal.
MODEL: Count repeated qualifying fifths on one principal without combining different surcharge types. No computation of double payments.
-/
namespace Talmud.RepeatedFifths
open Catalog

def test (v : Person) (instances : Nat) := if v=«rava» then instances else min instances 1

theorem split (a b : Nat) :
    test «rava» (a+b) = test «rava» a + test «rava» b ∧ (min (a+b) 1=min a 1+min b 1 ↔ a=0 ∨ b=0) := by
  simp [test] at * <;> omega

theorem boundary (n : Nat) :
    test «rava» n>min n 1 ↔ n≥2 := by
  simp [test] at * <;> omega

end Talmud.RepeatedFifths
