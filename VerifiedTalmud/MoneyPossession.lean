import VerifiedTalmud.Catalog

namespace Talmud.MoneyPossession
open Catalog
set_option autoImplicit false

def payment (p : Person) (u d : Prop) := d ∨ (p=«rav-huna» ∧ u)

theorem dispute (u d : Prop) : (payment «rav-huna» u d ∧ ¬payment «rav-nachman-b-yaakov» u d) ↔ u ∧ ¬d := by
  have diff : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold payment
  grind

theorem common (u d : Prop) (x : payment «rav-nachman-b-yaakov» u d) : payment «rav-huna» (¬u) d ∧ d := by
  have diff : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold payment at x
  unfold payment
  grind

end Talmud.MoneyPossession
