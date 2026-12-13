import VerifiedTalmud.Catalog

namespace Talmud.ThreatenedReading
open Catalog
set_option autoImplicit false

def readOnFourteen (d r : Prop) := ((d → r) ∧ (d → ¬r))

theorem challenge (d r : Prop) (x : readOnFourteen d r) : ¬d := by
  unfold readOnFourteen at *
  grind

theorem repair (d s r : Prop) : ((d → r) ∧ (s → ¬r) ∧ d) ↔ d ∧ r ∧ ¬s := by
  grind

end Talmud.ThreatenedReading
