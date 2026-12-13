import VerifiedTalmud.Catalog

namespace Talmud.CustomImplication
open Catalog
set_option autoImplicit false

def principle (p : Person) (h a : Prop) := (p=«abaye» ∨ p=«rava») ∧ (h → ¬a)

theorem nonconverse (a : Prop) : principle «abaye» False a ∧ principle «rava» False (¬a) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold principle at *
  grind

theorem positive (h a : Prop) (x : principle «abaye» h a) : principle «rava» h a ∧ (a → ¬h) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold principle at *
  grind

end Talmud.CustomImplication
