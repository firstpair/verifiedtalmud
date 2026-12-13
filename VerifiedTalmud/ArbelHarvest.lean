import VerifiedTalmud.Catalog

namespace Talmud.ArbelHarvest
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (f t : Prop) := p=«rav-zera» ∧ (f ∨ t)

theorem test (f t : Prop) : (sufficient «rav-zera» f t ∧ ¬(f ∧ t)) ↔ (f ↔ ¬t) := by
  unfold sufficient at *
  grind

theorem isolate (f t : Prop) : (sufficient «rav-zera» f t ∧ ¬ sufficient «rav-zera» False t) ↔ f ∧ ¬t := by
  unfold sufficient at *
  grind

end Talmud.ArbelHarvest
