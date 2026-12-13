import VerifiedTalmud.Catalog

namespace Talmud.FirstfruitGesture
open Catalog
set_option autoImplicit false

def approach (i c : Prop) := (i ∧ ¬c)

theorem filter (i c : Prop) : (i ∧ ¬approach i c) ↔ i ∧ c := by
  unfold approach at *
  grind

theorem distinguish (i c : Prop) (v : ¬approach i c) (j : i ∨ ¬c) : (i ↔ c) := by
  unfold approach at *
  grind

end Talmud.FirstfruitGesture
