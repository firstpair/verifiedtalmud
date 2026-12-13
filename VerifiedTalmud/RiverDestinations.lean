import VerifiedTalmud.Catalog

namespace Talmud.RiverDestinations
open Catalog
set_option autoImplicit false

def recipient (p : Person) (w g : Prop) := (p=«rav» ∧ w) ∨ (p=«rav-aha-b-yaakov» ∧ g)

theorem overlap (w g : Prop) : (recipient «rav» w g ∧ recipient «rav-aha-b-yaakov» w g) ↔ w ∧ g := by
  have distinct : «rav» ≠ «rav-aha-b-yaakov» := by decide
  unfold recipient at *
  grind

theorem difference (w g : Prop) : (¬ recipient «rav» w g ∧ recipient «rav-aha-b-yaakov» w g) ↔ g ∧ ¬w := by
  have distinct : «rav» ≠ «rav-aha-b-yaakov» := by decide
  unfold recipient at *
  grind

end Talmud.RiverDestinations
