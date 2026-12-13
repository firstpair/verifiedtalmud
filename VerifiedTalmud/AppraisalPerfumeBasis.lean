import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 66b:1-8. Rav Ashi asks which valuation determines Jerusalem’s ten dinars per hundred allowance.
MODEL: For property in blocks of five full hundreds the fifth reduction leaves four hundreds per block. Compare a single assessment only, without deciding frequency or which basis prevails.
-/
namespace Talmud.AppraisalPerfumeBasis
open Catalog

def test (v : Person) (a : Prop) (b n : Nat) := v=«rav-ashi» ∧ ((a ∧ n=10*(5*b) ∨ ¬a ∧ n=10*(4*b)))

theorem criterion (b m n : Nat) (h : test «rav-ashi» True b m) (q : test «rav-ashi» False b n) :
    m-n=10*b ∧ 4*m=5*n := by
  simp [test] at * <;> grind

theorem boundary (a b n : Nat) (h : test «rav-ashi» True a n) (k : test «rav-ashi» False b n) :
    (a=b ↔ n=0) ∧ 5*a=4*b := by
  simp [test] at * <;> grind

end Talmud.AppraisalPerfumeBasis
