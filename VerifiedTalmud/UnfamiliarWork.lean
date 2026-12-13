import VerifiedTalmud.Catalog

namespace Talmud.UnfamiliarWork
open Catalog
set_option autoImplicit false

def case (p : Person) (u w i : Prop) := p=«rav» ∧ (u ∧ w ∧ ¬i)

theorem refutation (u w i : Prop) (x : case «rav» u w i) : ¬(u → i) ∧ ¬(w → i) := by
  unfold case at *
  grind

theorem literal (u w i : Prop) (h : case «rav» u w i) : ¬case «rav» i w u ∧ ¬(u ↔ i) := by
  unfold case at *
  grind

end Talmud.UnfamiliarWork
