import VerifiedTalmud.Catalog

namespace Talmud.MixedVitality
open Catalog
set_option autoImplicit false

def answer (p : Person) (f c s l : Prop) := p=«abaye» ∧ (f ∧ ¬c ∧ (s ↔ ¬f) ∧ (l ↔ ¬c))

theorem twoTests (f c s l : Prop) (x : answer «abaye» f c s l) : ¬s ∧ l := by
  unfold answer at *
  grind

theorem single (f c v : Prop) : ¬answer «abaye» f c v v := by
  unfold answer at *
  grind

end Talmud.MixedVitality
