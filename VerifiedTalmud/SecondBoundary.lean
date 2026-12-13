import VerifiedTalmud.Catalog

namespace Talmud.SecondBoundary
open Catalog
set_option autoImplicit false

def continues (p : Person) (f e s : Prop) := p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (((f ∨ e) → s))

theorem loss (f e s : Prop) (h : continues «rabbi-yishmael-b-yohanan-b-berokah» f e s) (x : ¬s) : ¬f ∧ ¬e := by
  unfold continues at *
  grind

theorem either (s : Prop) : (continues «rabbi-yishmael-b-yohanan-b-berokah» True False s ∧ continues «rabbi-yishmael-b-yohanan-b-berokah» False True s) ↔ continues «rabbi-yishmael-b-yohanan-b-berokah» True True s := by
  unfold continues at *
  grind

end Talmud.SecondBoundary
