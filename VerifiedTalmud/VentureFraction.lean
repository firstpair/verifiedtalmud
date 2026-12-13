import VerifiedTalmud.Catalog

namespace Talmud.VentureFraction
open Catalog
set_option autoImplicit false

/-! SOURCE 68b:15 through 69a:1. MODEL Rav Ilish's share of profit
and his own burden of loss in sixths. Not simultaneous cash flows. -/
def reading (who : Person) (profit loss : Nat) :=
  who = «rav-ilish» ∧ ((profit = 3 ∧ loss = 2) ∨ (profit = 4 ∧ loss = 3))

theorem exact_spread (p l : Nat) :
    reading «rav-ilish» p l ↔ p = l+1 ∧ 2 ≤ l ∧ l ≤ 3 := by
  simp [reading]
  omega

theorem exactly_one_half (p l : Nat) (h : reading «rav-ilish» p l) :
    (p = 3 ↔ l ≠ 3) ∧ (l = 3 ↔ p ≠ 3) := by
  unfold reading at h
  omega

theorem sum_distinguishes (p l a b : Nat)
    (h : reading «rav-ilish» p l) (k : reading «rav-ilish» a b) :
    p+l = a+b ↔ p = a ∧ l = b := by
  rw [exact_spread] at h k
  omega

theorem asymmetric_rates (units p l : Nat) (h : reading «rav-ilish» p l) :
    p*units = l*units + units := by
  rw [((exact_spread _ _).mp h).1,Nat.add_mul,Nat.one_mul]

end Talmud.VentureFraction
