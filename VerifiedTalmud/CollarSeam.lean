import VerifiedTalmud.Catalog

namespace Talmud.CollarSeam
open Catalog
set_option autoImplicit false

def tear (p : Person) (f m s : Prop) := p=«rabbi-meir» ∧ ((m ↔ f) ∧ s)

theorem boundary (f m s : Prop) (h : tear «rabbi-meir» f m s) : ((m ↔ s) ↔ f) ∧ (¬m → s) := by
  unfold tear at *
  grind

theorem change (f m s : Prop) (h : tear «rabbi-meir» f m s) : tear «rabbi-meir» (¬f) (¬m) s ∧ ¬tear «rabbi-meir» (¬f) m s := by
  unfold tear at *
  grind

end Talmud.CollarSeam
