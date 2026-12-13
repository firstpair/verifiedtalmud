import VerifiedTalmud.Catalog

namespace Talmud.FruitStanding
open Catalog
set_option autoImplicit false

def standing (p : Person) (a f : Prop) := p=«abaye» ∧ (a ∨ f)

theorem exception (a f : Prop) : standing «abaye» a f ∧ ¬a ↔ f ∧ ¬a := by
  unfold standing at *
  grind

theorem test (a f : Prop) : ¬(standing «abaye» a f ↔ standing «abaye» (¬a) f) ↔ ¬f := by
  unfold standing at *
  grind

end Talmud.FruitStanding
