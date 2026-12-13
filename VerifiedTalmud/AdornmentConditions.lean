import VerifiedTalmud.Catalog

namespace Talmud.AdornmentConditions
open Catalog
set_option autoImplicit false

def compatible (p : Person) (w j : Prop) := p=«rebbi-nasa» ∧ ((w → ¬j) ∧ (j → ¬w))

theorem conflict (w j : Prop) : ¬compatible «rebbi-nasa» w j ↔ w ∧ j := by
  unfold compatible at *
  grind

theorem choice (w j : Prop) (x : compatible «rebbi-nasa» w j) (k : w ∨ j) : (w ↔ ¬j) ∧ compatible «rebbi-nasa» (¬w) (¬j) := by
  unfold compatible at *
  grind

end Talmud.AdornmentConditions
