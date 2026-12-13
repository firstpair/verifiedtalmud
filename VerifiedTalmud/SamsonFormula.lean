import VerifiedTalmud.Catalog

namespace Talmud.SamsonFormula
open Catalog
set_option autoImplicit false

def model (p : Person) (v d b : Prop) := p=«shimon-bar-yochai» ∧ ((d → ¬v) ∧ (b → v))

theorem origin (v d b : Prop) (x : model «shimon-bar-yochai» v d b) (h : d) : ¬b ∧ ¬v := by
  unfold model at *
  grind

theorem limit (d : Prop) : (model «shimon-bar-yochai» True d True ∧ model «shimon-bar-yochai» True d False) ↔ ¬d := by
  unfold model at *
  grind

end Talmud.SamsonFormula
