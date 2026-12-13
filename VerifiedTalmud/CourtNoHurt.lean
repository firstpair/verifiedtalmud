import VerifiedTalmud.Catalog

namespace Talmud.CourtNoHurt
open Catalog
set_option autoImplicit false

def answer (p : Person) (i f s : Prop) := p=«rav» ∧ (i ∧ ¬f ∧ ¬s)

theorem scope (i f s : Prop) (h : answer «rav» i f s) : (¬f ∧ ¬s) ∧ ¬(¬i ∧ ¬f) := by
  unfold answer at *
  grind

theorem independent (i f s : Prop) (h : i) : (¬answer «rav» i f s ↔ f ∨ s) := by
  unfold answer at *
  grind

end Talmud.CourtNoHurt
