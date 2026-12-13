import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 13a:4. Zeira responds to Jeremiah's one-third question with exact thresholds for quantities and cloth in 13a:5–6.
MODEL: Use a discrete resolution for a full measure and a test against one third by cross multiplication.
-/
namespace Talmud.FineThreshold
open Catalog

def passes (v : Person) (whole part : Nat) :=
  v = «rav-zera» ∧ whole ≤ 3*part

theorem least (n k : Nat) :
    passes «rav-zera» n k ↔ (n+2)/3 ≤ k := by
  simp [passes]; omega

theorem boundary (n k : Nat) :
    (passes «rav-zera» n (k+1) ∧ ¬ passes «rav-zera» n k) ↔
      3*k < n ∧ n ≤ 3*k+3 := by
  simp [passes]; omega

theorem precision (n k : Nat) :
    passes «rav-zera» (2*n) (2*k) ↔ passes «rav-zera» n k := by
  simp [passes]; omega

end Talmud.FineThreshold
