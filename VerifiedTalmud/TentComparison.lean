import VerifiedTalmud.Catalog

namespace Talmud.TentComparison
open Catalog
set_option autoImplicit false

def transfer (c t i : Prop) := ((c → t) ∧ (t → i))

theorem consequence (c t i : Prop) (h : transfer c t i) (x : c) : i ∧ ¬(t → ¬i) := by
  unfold transfer at *
  grind

theorem oneWay (c i : Prop) : (transfer c False i ∨ transfer c True i) ↔ (c → i) := by
  unfold transfer at *
  grind

end Talmud.TentComparison
