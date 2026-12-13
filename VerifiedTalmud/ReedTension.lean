import VerifiedTalmud.Catalog

namespace Talmud.ReedTension
open Catalog
set_option autoImplicit false

def cover (t w i : Prop) := ((t → i) ∧ (¬t → w))

theorem dilemma (t w i : Prop) (x : cover t w i) : i ∨ w := by
  unfold cover at *
  grind

theorem identify (t w i : Prop) (x : cover t w i) (h : ¬(w ∧ i)) : (t ↔ i) ∧ (¬t ↔ w) := by
  unfold cover at *
  grind

end Talmud.ReedTension
