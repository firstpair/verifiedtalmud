import VerifiedTalmud.Catalog

namespace Talmud.CrimsonPlacement
open Catalog
set_option autoImplicit false

def addresses (r h e t : Prop) := ((¬e ∨ h) ∧ (¬t ∨ r))

theorem bothRisks (r h : Prop) : (addresses r h True False ∧ addresses r h False True) ↔ addresses r h True True := by
  unfold addresses at *
  grind

theorem splitNeeded (r h : Prop) (x : addresses r h True True) : r ∧ h ∧ ¬ addresses True False True False ∧ ¬ addresses False True False True := by
  unfold addresses at *
  grind

end Talmud.CrimsonPlacement
