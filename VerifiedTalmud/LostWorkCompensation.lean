import VerifiedTalmud.Catalog

namespace Talmud.LostWorkCompensation
open Catalog
set_option autoImplicit false

def compatible (p : Person) (f w v : Prop) := p=«rav-huna» ∧ ((f → ¬v) ∧ (w → v))

theorem separate (f w v : Prop) (x : compatible «rav-huna» f w v) : ¬(f ∧ w) ∧ (w → ¬f) := by
  unfold compatible at *
  grind

theorem payment (f w v : Prop) (x : compatible «rav-huna» f w v) (a : f ∨ w) : (v ↔ w) ∧ (¬v ↔ f) := by
  unfold compatible at *
  grind

end Talmud.LostWorkCompensation
