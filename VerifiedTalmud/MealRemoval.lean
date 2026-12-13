import VerifiedTalmud.Catalog

namespace Talmud.MealRemoval
open Catalog
set_option autoImplicit false

def interval (p : Person) (e g x : Nat) := p=«rav-nahman-b-yitzhak» ∧ (e≤x ∧ x<g)

theorem meal (e g x : Nat) (h : interval «rav-nahman-b-yitzhak» e g x) : e<g ∧ ¬interval «rav-nahman-b-yitzhak» e g g := by
  unfold interval at *
  grind

theorem nested (e g x y : Nat) (h : interval «rav-nahman-b-yitzhak» e g x) (s : x≤y) (k : ¬interval «rav-nahman-b-yitzhak» e g y) : g≤y := by
  unfold interval at *
  grind

end Talmud.MealRemoval
