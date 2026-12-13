import VerifiedTalmud.Catalog

namespace Talmud.StorageMeasure
open Catalog
set_option autoImplicit false

def scope (p : Person) (m s : Prop) := p=«shimon-bar-yochai» ∧ (m ∧ s)

theorem contrast (m s : Prop) : (m ∧ ¬scope «shimon-bar-yochai» m s) ↔ m ∧ ¬s := by
  unfold scope at *
  grind

theorem discrimination (m s : Prop) : (m ↔ scope «shimon-bar-yochai» m s) ∧ m ↔ scope «shimon-bar-yochai» m True ∧ s := by
  unfold scope at *
  grind

end Talmud.StorageMeasure
