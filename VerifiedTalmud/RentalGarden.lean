import VerifiedTalmud.Catalog

namespace Talmud.RentalGarden
open Catalog
set_option autoImplicit false

def useArea (p : Person) (g b : Prop) := g ∧ (p=«rav-nachman-b-yaakov» ∧ ¬b ∨ p=«rava» ∧ b)

theorem separate (g b : Prop) (x : useArea «rav-nachman-b-yaakov» g b ∨ useArea «rava» g b) : g ∧ (b ↔ useArea «rava» g b) := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rava» := by decide
  unfold useArea at *
  grind

theorem outside (g b : Prop) : (¬useArea «rav-nachman-b-yaakov» g b ∧ ¬useArea «rava» g b) ↔ ¬g := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rava» := by decide
  unfold useArea at *
  grind

end Talmud.RentalGarden
