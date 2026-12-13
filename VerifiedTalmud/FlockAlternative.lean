import VerifiedTalmud.Catalog

namespace Talmud.FlockAlternative
open Catalog
set_option autoImplicit false

def permits (p : Person) (s h f : Prop) := p=«rabbi-yoshiah» ∧ ((h ∧ f) ∨ (s ∧ (h ∨ f)))

theorem split (h f : Prop) : (permits «rabbi-yoshiah» True h f ∧ ¬permits «rabbi-yoshiah» False h f) ↔ ¬(h ↔ f) := by
  unfold permits at *
  grind

theorem unchanged (s : Prop) : permits «rabbi-yoshiah» s True True ∧ ¬permits «rabbi-yoshiah» s False False := by
  unfold permits at *
  grind

end Talmud.FlockAlternative
