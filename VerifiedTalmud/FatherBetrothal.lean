import VerifiedTalmud.Catalog

namespace Talmud.FatherBetrothal
open Catalog
set_option autoImplicit false

def objection (p : Person) (f d a : Prop) := p=«rava» ∧ ((f → ¬d) ∧ (¬f → ¬a))

theorem exhaust (f d a : Prop) (h : objection «rava» f d a) : ¬(d ∧ a) ∧ (d → ¬f) := by
  unfold objection at *
  grind

theorem force (f d a : Prop) (h : objection «rava» f d a) : (a → f ∧ ¬d) ∧ (d → ¬a) := by
  unfold objection at *
  grind

end Talmud.FatherBetrothal
