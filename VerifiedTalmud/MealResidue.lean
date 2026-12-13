import VerifiedTalmud.Catalog

namespace Talmud.MealResidue
open Catalog
set_option autoImplicit false

def disagreement (p : Person) (d f : Prop) := p=«rabbi-elazar-b-shimon» ∧ (d → f)

theorem uncertain (d f : Prop) (x : disagreement «rabbi-elazar-b-shimon» d f) (k : ¬f) : ¬d ∧ ¬disagreement «rabbi-elazar-b-shimon» True f := by
  unfold disagreement at *
  grind

theorem converse (f : Prop) : (disagreement «rabbi-elazar-b-shimon» True f ∧ disagreement «rabbi-elazar-b-shimon» False f) ↔ f := by
  unfold disagreement at *
  grind

end Talmud.MealResidue
