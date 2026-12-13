import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryFeeding
open Catalog
set_option autoImplicit false

def feeding (p : Person) (w j l : Prop) := p=«rava» ∧ (¬(w ∧ j) ∧ (l ↔ j))

theorem standing (w j l : Prop) (x : feeding «rava» w j l) : (w → ¬l) ∧ (¬w ∧ ¬l ↔ ¬w ∧ ¬j) := by
  unfold feeding at *
  grind

theorem overreach (w j : Prop) : (feeding «rava» w j (¬w) ↔ (w ↔ ¬j)) := by
  unfold feeding at *
  grind

end Talmud.OrdinaryFeeding
