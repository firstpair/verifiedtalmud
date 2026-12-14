import VerifiedTalmud.Catalog

namespace Talmud.RoofDisputeScope
open Catalog
set_option autoImplicit false

def versions (p : Person) (c e : Prop) := p=«rav-huna» ∧ ¬c ∧ e ∨ p=«rav-nachman-b-yaakov» ∧ c

theorem reject (c e g : Prop) (y : g) (z : g → c) : ¬versions «rav-huna» c e ∧ versions «rav-nachman-b-yaakov» c e := by
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold versions at *
  grind

theorem survives : versions «rav-nachman-b-yaakov» True False ∧ versions «rav-nachman-b-yaakov» True True ∧ ¬versions «rav-huna» True True := by
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold versions at *
  grind

end Talmud.RoofDisputeScope
