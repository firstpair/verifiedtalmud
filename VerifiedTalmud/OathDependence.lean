import VerifiedTalmud.Catalog

namespace Talmud.OathDependence
open Catalog
set_option autoImplicit false

def delivery (p : Person) (y n : Prop) := p=«rabbi-tarfon» ∧ ¬y ∧ ¬n ∨ p=«rabbi-akiva» ∧ y ∧ n

theorem mismatch (y n : Prop) (h : delivery «rabbi-tarfon» y n ∨ delivery «rabbi-akiva» y n) : (y ↔ n) ∧ ¬(y ∧ ¬n) := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold delivery at *
  grind

theorem identify (y n : Prop) (x : delivery «rabbi-tarfon» y n ∨ delivery «rabbi-akiva» y n) : (delivery «rabbi-akiva» y n ↔ n) ∧ (delivery «rabbi-tarfon» y n ↔ ¬y) := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold delivery at *
  grind

end Talmud.OathDependence
