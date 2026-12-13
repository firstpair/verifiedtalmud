import VerifiedTalmud.Catalog

namespace Talmud.KindSurvival
open Catalog
set_option autoImplicit false

def kind (p : Person) (k v i : Prop) := p=«rabbi-meir» ∧ ((i → k) ∧ (v → k))

theorem individual (k i : Prop) (h : kind «rabbi-meir» k False i) (x : i) : k ∧ ¬(i → False) := by
  unfold kind at *
  grind

theorem test (k v : Prop) : (kind «rabbi-meir» k v True ∧ kind «rabbi-meir» k v False) ↔ k := by
  unfold kind at *
  grind

end Talmud.KindSurvival
