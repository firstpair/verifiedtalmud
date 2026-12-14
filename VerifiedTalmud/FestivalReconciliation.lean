import VerifiedTalmud.Catalog

namespace Talmud.FestivalReconciliation
open Catalog
set_option autoImplicit false

def scope (p : Person) (i f l : Prop) := p=«shimon-bar-yochai» ∧ ((l ↔ i ∨ f))

theorem localize (i l j v : Prop) (x : scope «shimon-bar-yochai» i False l) (y : scope «shimon-bar-yochai» j False v) (k : l ∧ ¬v) : i ∧ ¬j ∧ ¬(i ↔ j) := by
  unfold scope at *
  grind

theorem limit (f i : Prop) (x : scope «shimon-bar-yochai» False f True) : f ∧ scope «shimon-bar-yochai» i f True ∧ ¬(scope «shimon-bar-yochai» i f False) := by
  unfold scope at *
  grind

end Talmud.FestivalReconciliation
