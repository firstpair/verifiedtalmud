import VerifiedTalmud.Catalog

namespace Talmud.AshesCausality
open Catalog
set_option autoImplicit false

def conditions (t d v : Prop) := ((t → ¬d) ∧ (v → d))

theorem invalid (t d v : Prop) (x : conditions t d v) (y : t) : ¬v ∧ ¬d := by
  unfold conditions at *
  grind

theorem counter : conditions False True True ∧ conditions False True False := by
  unfold conditions at *
  grind

end Talmud.AshesCausality
