import VerifiedTalmud.Catalog

namespace Talmud.DefectiveSandal
open Catalog
set_option autoImplicit false

def valid (p : Person) (d : Prop) := p=«rav-pappi» ∧ ¬d ∨ p=«rav-pappa»

theorem difference (d : Prop) : valid «rav-pappa» d ∧ ¬valid «rav-pappi» d ↔ d := by
  have distinct : «rav-pappi» ≠ «rav-pappa» := by decide
  unfold valid at *
  grind

theorem identify (p : Person) (d : Prop) (h : valid p d) (a : d) : p=«rav-pappa» ∧ valid p False ∧ ¬valid «rav-pappi» True := by
  have distinct : «rav-pappi» ≠ «rav-pappa» := by decide
  unfold valid at *
  grind

end Talmud.DefectiveSandal
