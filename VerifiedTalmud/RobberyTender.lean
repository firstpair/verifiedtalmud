import VerifiedTalmud.Catalog

namespace Talmud.RobberyTender
open Catalog
set_option autoImplicit false

def remedy (t u c : Prop) := ((c ↔ t ∨ ¬u))

theorem contrast (u : Prop) : (remedy True u True ∧ remedy False u False) ↔ u := by
  unfold remedy at *
  grind

theorem diagnosis (t u : Prop) (x : remedy t u True) (y : u) : t ∧ ¬remedy t False False := by
  unfold remedy at *
  grind

end Talmud.RobberyTender
