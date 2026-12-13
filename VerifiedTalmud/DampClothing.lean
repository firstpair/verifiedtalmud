import VerifiedTalmud.Catalog

namespace Talmud.DampClothing
open Catalog
set_option autoImplicit false

def opinions (s r a b : Prop) := ((s ↔ ¬r) ∧ (a ↔ ¬s) ∧ (b ↔ ¬r))

theorem symmetry (s r a b : Prop) (x : opinions s r a b) : (a ↔ r) ∧ (b ↔ s) := by
  unfold opinions at *
  grind

theorem undecided : opinions True False False True ∧ opinions False True True False := by
  unfold opinions at *
  grind

end Talmud.DampClothing
