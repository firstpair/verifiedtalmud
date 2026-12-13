import VerifiedTalmud.Catalog

namespace Talmud.ExpressExceptions
open Catalog
set_option autoImplicit false

def scope (p : Person) (g m a : Prop) := p=«shimon-bar-yochai» ∧ ((g → m ∧ a) ∧ (¬g → m))

theorem narrow (g m a : Prop) (x : scope «shimon-bar-yochai» g m a) (q : ¬a) : ¬g ∧ m := by
  unfold scope at *
  grind

theorem indeterminate (g m : Prop) : (scope «shimon-bar-yochai» g m True ∧ scope «shimon-bar-yochai» g m False) ↔ ¬g ∧ m := by
  unfold scope at *
  grind

end Talmud.ExpressExceptions
