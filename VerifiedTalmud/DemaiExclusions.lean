import VerifiedTalmud.Catalog

namespace Talmud.DemaiExclusions
open Catalog
set_option autoImplicit false

def exempt (p : Person) (d f s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬d ∧ ¬f ∧ ¬s)

theorem lot (d f s : Prop) : (exempt «rabbi-yehudah-b-ilai» d f s ∧ ¬exempt «rabbi-yehudah-b-ilai» True f s) ↔ ¬d ∧ ¬f ∧ ¬s := by
  unfold exempt at *
  grind

theorem separate (d f s : Prop) (x : ¬exempt «rabbi-yehudah-b-ilai» d f s) (h : ¬d) (k : ¬s) : f ∧ exempt «rabbi-yehudah-b-ilai» d False s := by
  unfold exempt at *
  grind

end Talmud.DemaiExclusions
