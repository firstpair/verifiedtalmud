import VerifiedTalmud.Catalog

namespace Talmud.ElectiveClause
open Catalog
set_option autoImplicit false

def options (e d u : Prop) := ((d ↔ e) ∧ (u ↔ e))

theorem lawful (e d u : Prop) (x : options e d u) : (¬u ↔ ¬d) ∧ (d → u) := by
  unfold options at *
  grind

theorem optional : options False False False ∧ options True True True ∧ ¬options False True True := by
  unfold options at *
  grind

end Talmud.ElectiveClause
