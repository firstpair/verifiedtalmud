import VerifiedTalmud.Catalog

namespace Talmud.TroughCapacity
open Catalog
set_option autoImplicit false

def portions (p : Person) (k u : Nat) := p=«rav-yosef-b-chiyya» ∧ (u=1 ∨ u=2) ∨ p=«ulla» ∧ (u=k ∨ u=2*k)

theorem scale (k a b : Nat) (h : 2<k) (x : portions «rav-yosef-b-chiyya» k a) (y : portions «ulla» k b) : a<b ∧ 2*a<b+b := by
  have distinct : «rav-yosef-b-chiyya» ≠ «ulla» := by decide
  unfold portions at *
  grind

theorem conversion (k a : Nat) (x : portions «rav-yosef-b-chiyya» k a) : portions «ulla» k (k*a) ∧ (2<k → ¬portions «ulla» k a) := by
  have d : «rav-yosef-b-chiyya» ≠ «ulla» := by decide
  unfold portions at *
  have z : a=1 ∨ a=2 := by grind
  rcases z with rfl|rfl <;> simp <;> grind

end Talmud.TroughCapacity
