import VerifiedTalmud.Catalog

namespace Talmud.PermissionAndChildren
open Catalog
set_option autoImplicit false

def answer (a c : Prop) := (a ∧ c)

theorem stronger (a c : Prop) (h : answer a c) : ¬(a → ¬c) ∧ ¬(c → ¬a) := by
  unfold answer at *
  grind

theorem limited (a : Prop) : (answer a True ∧ ¬answer a False) ↔ a := by
  unfold answer at *
  grind

end Talmud.PermissionAndChildren
