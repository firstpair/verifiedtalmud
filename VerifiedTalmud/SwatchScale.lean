import VerifiedTalmud.Catalog

namespace Talmud.SwatchScale
open Catalog
set_option autoImplicit false

def scale (p : Person) (w h : Nat) := p=«rava» ∧ 12≤w ∧ 12≤h

theorem distinguish (w h : Nat) (x : 3≤w) (y : 3≤h) : ¬scale «rava» w h ↔ 3≤min w h ∧ min w h<12 := by
  simp only [scale, eq_self, true_and] at *
  by_cases hw : w ≤ h
  · rw [Nat.min_eq_left hw]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

theorem trim (w h k : Nat) (x : scale «rava» w h) : scale «rava» (w-k) (h-k) ↔ k≤min w h-12 := by
  simp only [scale, eq_self, true_and] at *
  by_cases hw : w ≤ h
  · rw [Nat.min_eq_left hw]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

end Talmud.SwatchScale
