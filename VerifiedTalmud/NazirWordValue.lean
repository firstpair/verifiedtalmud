import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22b:8. Rav Mattana derives thirty from the numerical value of yihyeh.
MODEL: Use two yods of ten and two hehs of five. Compare a shortened count with the complete derivation using standard numerical weights.
-/
namespace Talmud.NazirWordValue
open Catalog

def test (v : Person) (y h n : Nat) := v=«rav-matenah» ∧ (y≤2 ∧ h≤2 ∧ n=10*y+5*h)

theorem criterion (y h n : Nat) (q : test «rav-matenah» y h n) :
    n≤30 ∧ (n=30 ↔ y=2 ∧ h=2) := by
  simp [test] at * <;> grind

theorem boundary (y h n : Nat) (q : test «rav-matenah» y h n) (k : y+h=3) :
    (n=20 ∧ y=1) ∨ (n=25 ∧ h=1) := by
  simp [test] at * <;> grind

end Talmud.NazirWordValue
