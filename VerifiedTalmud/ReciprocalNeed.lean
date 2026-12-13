import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalNeed
open Catalog
set_option autoImplicit false

def proposals (f s d h : Prop) := ((f → d) ∧ (s → h))

theorem independence (f s : Prop) : (proposals f s True False ↔ ¬s) ∧ (proposals f s False True ↔ ¬f) := by
  unfold proposals at *
  grind

theorem joint (d h : Prop) : (proposals True True d h ↔ d ∧ h) ∧ proposals False False d h := by
  unfold proposals at *
  grind

end Talmud.ReciprocalNeed
