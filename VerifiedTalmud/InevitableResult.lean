import VerifiedTalmud.Catalog

namespace Talmud.InevitableResult
open Catalog
set_option autoImplicit false

def ban (p : Person) (i j r : Prop) := p=«shimon-bar-yochai» ∧ (j ∧ (r ↔ i))

theorem gap (i j r : Prop) (h : ban «shimon-bar-yochai» i j r) : (j ∧ ¬r) ↔ ¬i := by
  unfold ban at *
  grind

theorem stopper (j r : Prop) (h : ban «shimon-bar-yochai» True j r) : j ∧ r ∧ ¬ban «shimon-bar-yochai» False j r := by
  unfold ban at *
  grind

end Talmud.InevitableResult
