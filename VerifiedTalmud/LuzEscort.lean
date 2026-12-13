import VerifiedTalmud.Catalog

namespace Talmud.LuzEscort
open Catalog
set_option autoImplicit false

def indication (p : Person) (f t w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (f ∧ ¬t ∧ ¬w)

theorem silent (f t w : Prop) (h : indication «rabbi-yochanan-b-napacha» f t w) : ¬(f → t ∨ w) ∧ ¬(¬w → ¬f) := by
  unfold indication at *
  grind

theorem analogy (f t w r : Prop) (h : indication «rabbi-yochanan-b-napacha» f t w) (x : f → r) : r ∧ ¬(r → w) := by
  unfold indication at *
  grind

end Talmud.LuzEscort
