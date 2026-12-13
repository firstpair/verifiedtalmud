import VerifiedTalmud.Catalog

namespace Talmud.StandingTear
open Catalog
set_option autoImplicit false

def tear (p : Person) (f s : Prop) := p=«amemar» ∧ (f ∧ s)

theorem repeatTear (f s : Prop) (x : f) : ¬tear «amemar» f s ↔ ¬s := by
  unfold tear at *
  grind

theorem separate (f s : Prop) : (tear «amemar» f True ∧ tear «amemar» True s) ↔ tear «amemar» f s := by
  unfold tear at *
  grind

end Talmud.StandingTear
