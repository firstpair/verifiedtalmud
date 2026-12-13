import VerifiedTalmud.Catalog

namespace Talmud.FlowingAnalogy
open Catalog
set_option autoImplicit false

def movable (p : Person) (f y a : Prop) := p=«rav-hanan-b-rabbah» ∧ (f ∧ (y ∨ a))

theorem extend (f y : Prop) : (movable «rav-hanan-b-rabbah» f y True ∧ ¬ movable «rav-hanan-b-rabbah» f y False) ↔ f ∧ ¬y := by
  unfold movable at *
  grind

theorem irrelevant (y a : Prop) : ¬ movable «rav-hanan-b-rabbah» False y a ∧ (movable «rav-hanan-b-rabbah» True y a ↔ y ∨ a) := by
  unfold movable at *
  grind

end Talmud.FlowingAnalogy
