import VerifiedTalmud.Catalog

namespace Talmud.RemittedFine
open Catalog
set_option autoImplicit false

def defense (p : Person) (o w r : Prop) := p=«rabbi-yirmeyah» ∧ o ∧ w ∧ r

theorem objection (o w r : Prop) (x : defense «rabbi-yirmeyah» o w r) : ¬defense «rabbi-yirmeyah» o w (¬r) ∧ o ∧ w := by
  unfold defense at *
  grind

theorem limit (o w : Prop) : ¬defense «rabbi-yirmeyah» o w True ↔ ¬o ∨ ¬w := by
  unfold defense at *
  grind

end Talmud.RemittedFine
