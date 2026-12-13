import VerifiedTalmud.Catalog

namespace Talmud.FinalPause
open Catalog
set_option autoImplicit false

/- Number the five listed junctures starting at one. -/
def pause (p : Person) (i : Nat) :=
  1 ≤ i ∧ i ≤ 5 ∧ (p = «rabbi-yehudah-b-ilai» → i ≠ 5)

theorem safe_range (lo hi : Nat) (h : lo ≤ hi) :
    (∀ i, lo ≤ i → i ≤ hi → pause «rabbi-yehudah-b-ilai» i) ↔ 1 ≤ lo ∧ hi ≤ 4 := by
  constructor
  · intro f
    have a := f lo (Nat.le_refl _) h
    have b := f hi h (Nat.le_refl _)
    simp [pause] at a b
    omega
  · intro bounds i l u
    simp [pause]
    omega

theorem adjacent (i : Nat) :
    pause «rabbi-yehudah-b-ilai» i ∧ ¬pause «rabbi-yehudah-b-ilai» (i+1) ↔ i=4 := by
  simp [pause]
  omega

end Talmud.FinalPause
