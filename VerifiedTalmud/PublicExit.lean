import VerifiedTalmud.Catalog

namespace Talmud.PublicExit
open Catalog
set_option autoImplicit false

def publicity (e r p : Prop) := (e ∧ ¬r ∧ (p ↔ e ∧ ¬r))

theorem impression (e r p : Prop) (h : publicity e r p) : p ∧ ¬(e → r) := by
  unfold publicity at *
  grind

theorem reveal (e r p : Prop) (h : publicity e r p) : ¬(p ↔ e ∧ ¬True) ∧ ¬(p ↔ False ∧ ¬r) := by
  unfold publicity at *
  grind

end Talmud.PublicExit
