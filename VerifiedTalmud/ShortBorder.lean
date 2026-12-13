import VerifiedTalmud.Catalog
/-! 62a:2–3. Aligned opposite borders separated by distance w. Compare twice the areas to avoid fractions. The triangle is an objection. -/
namespace Talmud.ShortBorder
open Catalog

def doubled (p : Person) (w a b : Nat) := if p = «rav» then 2*w*min a b else 0
theorem wedge (w a b : Nat) (h : a ≤ b) :
    doubled «rav» w a b + w*(b-a) = w*(a+b) := by
  rw [show doubled «rav» w a b = 2*w*a by simp [doubled,Nat.min_eq_left h]]
  rw [Nat.mul_sub,Nat.mul_add,Nat.mul_assoc]
  have := Nat.mul_le_mul_left w h
  omega
theorem equality (w a b : Nat) (h : a ≤ b) (hw : 0 < w) :
    doubled «rav» w a b = w*(a+b) ↔ a = b := by
  have u := wedge w a b h
  constructor
  · intro e
    have z : w*(b-a) = 0 := by omega
    rcases Nat.mul_eq_zero.mp z with hh | hh <;> omega
  · intro e; subst b; simpa using u

end Talmud.ShortBorder
