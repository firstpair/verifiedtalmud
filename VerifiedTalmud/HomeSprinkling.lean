import VerifiedTalmud.Catalog

namespace Talmud.HomeSprinkling
open Catalog
set_option autoImplicit false

def exempt (p : Person) (h a : Prop) := p=«shimon-bar-yochai» ∧ (h ∨ ¬a)

theorem gap (a : Prop) : (exempt «shimon-bar-yochai» True a ∧ ¬ exempt «shimon-bar-yochai» False a) ↔ a := by
  unfold exempt at *
  grind

theorem evidence (h : Prop) : (exempt «shimon-bar-yochai» h True ↔ exempt «shimon-bar-yochai» h False) ↔ h := by
  unfold exempt at *
  grind

end Talmud.HomeSprinkling
