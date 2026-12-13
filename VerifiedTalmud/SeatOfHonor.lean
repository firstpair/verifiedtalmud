import VerifiedTalmud.Catalog

namespace Talmud.SeatOfHonor
open Catalog
set_option autoImplicit false

def honor (p : Person) (k f r : Prop) := p=«yehoshafat» ∧ (k ∧ ¬f ∧ r)

theorem contrast (k f r : Prop) (x : honor «yehoshafat» k f r) : ¬(r → f) ∧ (k ↔ ¬f) := by
  unfold honor at *
  grind

theorem roles (k f r : Prop) (x : honor «yehoshafat» k f r) : ¬honor «yehoshafat» f k r ∧ ¬(k → f) := by
  unfold honor at *
  grind

end Talmud.SeatOfHonor
