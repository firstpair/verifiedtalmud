import VerifiedTalmud.Catalog

namespace Talmud.FloatingCourtyard
open Catalog
set_option autoImplicit false

def mobile (p : Person) (s e : Prop) := p=«rava» ∧ (s ∨ e)

theorem boat (s e : Prop) : (mobile «rava» s e ∧ ¬s) ↔ ¬s ∧ e := by
  unfold mobile at *
  grind

theorem analogous (s e b : Prop) (x : mobile «rava» s e) (y : ¬s) (z : mobile «rava» s b) : e ∧ b := by
  unfold mobile at *
  grind

end Talmud.FloatingCourtyard
