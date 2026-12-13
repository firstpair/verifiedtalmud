import VerifiedTalmud.Catalog

namespace Talmud.ProvisionalExclusions
open Catalog
set_option autoImplicit false

def due (p : Person) (u d : Prop) := p=«rabbi-meir» ∧ u ∧ ¬d

theorem failure (u d : Prop) (x : u ∨ ¬d) : ¬due «rabbi-meir» u d ↔ (u ↔ d) := by
  unfold due at *
  grind

theorem resolve (u d : Prop) (a : due «rabbi-meir» u d) : ¬due «rabbi-meir» False d ∧ ¬due «rabbi-meir» u True ∧ ¬d := by
  unfold due at *
  grind

end Talmud.ProvisionalExclusions
