import VerifiedTalmud.Catalog

namespace Talmud.SpringOverride
open Catalog
set_option autoImplicit false

def reasons (a i r : Prop) := ((a ↔ i ∨ r))

theorem ambiguity (i : Prop) : reasons True i True ∧ (reasons True i False ↔ i) := by
  unfold reasons at *
  grind

theorem separation (a i r : Prop) (h : reasons a i r) : (a ∧ ¬i ↔ r ∧ ¬i) ∧ (¬a → ¬i ∧ ¬r) := by
  unfold reasons at *
  grind

end Talmud.SpringOverride
