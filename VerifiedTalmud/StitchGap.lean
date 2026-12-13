import VerifiedTalmud.Catalog

namespace Talmud.StitchGap
open Catalog
set_option autoImplicit false

def joined (p : Person) (passes : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ 3 ≤ passes

theorem separate (a b : Nat) (ha : ¬joined «rabbi-yehudah-b-ilai» a) (hb : ¬joined «rabbi-yehudah-b-ilai» b) :
    joined «rabbi-yehudah-b-ilai» (a+b) ↔ (a=1 ∧ b=2) ∨ (a=2 ∧ 1≤b) := by
  simp [joined] at *
  omega

theorem ends (k : Nat) :
    joined «rabbi-yehudah-b-ilai» (2*k) ↔ k ≥ 2 := by
  simp [joined]
  omega

end Talmud.StitchGap
