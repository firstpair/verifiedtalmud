import VerifiedTalmud.Catalog
/-! 50a:13. APPLICATION Represent the formula for groups of at least ten as a single class. Leave smaller groups outside the comparison. -/
namespace Talmud.ZimmunHundred
open Catalog

def sameClass (ruling view : Person) (n m : Nat) :=
  ruling = «rava» ∧ view = «rabbi-akiva» ∧ 10 ≤ n ∧ 10 ≤ m

theorem existing (n : Nat) :
    (sameClass «rava» «rabbi-akiva» n 100 ∧ n < 100) ↔ 10 ≤ n ∧ n ≤ 99 := by
  simp [sameClass]; omega

theorem extension (n k : Nat) (h : sameClass «rava» «rabbi-akiva» n 100) :
    sameClass «rava» «rabbi-akiva» n (n+k) := by simp [sameClass] at *; omega

end Talmud.ZimmunHundred
