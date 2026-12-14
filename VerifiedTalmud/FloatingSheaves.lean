import VerifiedTalmud.Catalog

namespace Talmud.FloatingSheaves
open Catalog
set_option autoImplicit false

def scope (p : Person) (o f a : Prop) := p=«rabbi-yirmeyah» ∧ (o ∧ (¬f ∨ a))

theorem openQuestion (f : Prop) : ¬scope «rabbi-yirmeyah» False f True ∧ ¬scope «rabbi-yirmeyah» False f False := by
  unfold scope at *
  grind

theorem witness (o f : Prop) : ¬(scope «rabbi-yirmeyah» o f True ↔ scope «rabbi-yirmeyah» o f False) ↔ o ∧ f := by
  unfold scope at *
  grind

end Talmud.FloatingSheaves
