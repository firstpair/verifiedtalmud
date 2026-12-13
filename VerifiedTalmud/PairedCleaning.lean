import VerifiedTalmud.Catalog

namespace Talmud.PairedCleaning
open Catalog
set_option autoImplicit false

def common (w r : Prop) := (w ∧ r)

theorem single (w r : Prop) : ((w ∨ r) ∧ ¬ common w r) ↔ ¬(w ↔ r) := by
  unfold common at *
  grind

theorem asymmetry (w r : Prop) : (w ∧ ¬ common w r) ↔ w ∧ ¬r := by
  unfold common at *
  grind

end Talmud.PairedCleaning
