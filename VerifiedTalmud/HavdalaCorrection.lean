import VerifiedTalmud.Catalog

namespace Talmud.HavdalaCorrection
open Catalog
set_option autoImplicit false

def restart (p : Person) (a c : Prop) := p=«rav-sheshet» ∧ (¬a ∧ ¬c)

theorem corrected (a c : Prop) : (¬restart «rav-sheshet» a c ∧ ¬(a ∧ c)) ↔ (a ∧ ¬c ∨ c ∧ ¬a) := by
  unfold restart at *
  grind

theorem prayer (a c : Prop) (h : a ∨ c) (k : ¬c) : a ∧ ¬restart «rav-sheshet» a c ∧ ¬(a ∧ c) := by
  unfold restart at *
  grind

end Talmud.HavdalaCorrection
