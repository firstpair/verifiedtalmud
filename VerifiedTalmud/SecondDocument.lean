import VerifiedTalmud.Catalog

namespace Talmud.SecondDocument
open Catalog
set_option autoImplicit false

def schools (e s h : Prop) := (¬s ∧ (h ↔ e))

theorem evidence (e s h : Prop) (x : schools e s h) : (¬s ∧ h) ↔ e := by
  unfold schools at *
  grind

theorem common (e s h : Prop) (x : schools e s h) : (s ↔ h) ↔ ¬e := by
  unfold schools at *
  grind

end Talmud.SecondDocument
