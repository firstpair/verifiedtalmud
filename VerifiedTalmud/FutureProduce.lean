import VerifiedTalmud.Catalog

namespace Talmud.FutureProduce
open Catalog
set_option autoImplicit false

def retract (p : Person) (g : Prop) := p=«rav-huna» ∧ ¬g ∨ p=«rav-nachman-b-yaakov»

theorem split (g : Prop) : retract «rav-nachman-b-yaakov» g ∧ ¬retract «rav-huna» g ↔ g := by
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold retract at *
  grind

theorem progress (g h : Prop) (x : retract «rav-huna» g) (y : ¬retract «rav-huna» h) : ¬g ∧ h ∧ retract «rav-nachman-b-yaakov» h := by
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold retract at *
  grind

end Talmud.FutureProduce
