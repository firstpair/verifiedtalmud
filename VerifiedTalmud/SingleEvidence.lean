import VerifiedTalmud.Catalog

namespace Talmud.SingleEvidence
open Catalog
set_option autoImplicit false

def grounds (p : Person) (g i t : Prop) := p=«rav-chisda» ∧ ((i → g) ∧ ¬t)

theorem limit (g i t : Prop) (x : grounds «rav-chisda» g i t) (h : i) : g ∧ ¬(i → t) ∧ ¬(g → t) := by
  unfold grounds at *
  grind

theorem support (g t : Prop) : (grounds «rav-chisda» g True t ∧ grounds «rav-chisda» g False t) ↔ g ∧ ¬t := by
  unfold grounds at *
  grind

end Talmud.SingleEvidence
