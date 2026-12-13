import VerifiedTalmud.Catalog

namespace Talmud.DelayedPossession
open Catalog
set_option autoImplicit false

def payment (s d : Prop) := (s ∧ ¬d)

theorem specific (s d : Prop) (h : ¬payment s d) (k : s) : d ∧ payment s False := by
  unfold payment at *
  grind

theorem late (s d : Prop) : (payment s False ∧ ¬payment s d) ↔ s ∧ d := by
  unfold payment at *
  grind

end Talmud.DelayedPossession
