import VerifiedTalmud.Catalog

namespace Talmud.MealFractionsCombined
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (a x y : Nat) := (p=«rav-yosef-b-chiyya» ∧ a≤x ∧ a≤y) ∨ (p=«rabbah-b-nachmani» ∧ 2*a≤x+y)

theorem inclusion (a x y : Nat) (h : sufficient «rav-yosef-b-chiyya» a x y) : sufficient «rabbah-b-nachmani» a x y ∧ a≤min x y := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» := by decide
  unfold sufficient at *
  grind

theorem difference (a x y : Nat) (h : x+y=2*a) : (sufficient «rabbah-b-nachmani» a x y ∧ ¬sufficient «rav-yosef-b-chiyya» a x y ↔ x≠y) := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» := by decide
  unfold sufficient at *
  grind

end Talmud.MealFractionsCombined
