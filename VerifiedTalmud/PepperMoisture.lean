import VerifiedTalmud.Catalog

namespace Talmud.PepperMoisture
open Catalog
set_option autoImplicit false

def reconciled (p : Person) (moist dry : Prop) :=
  (p=«rava» ∧ ¬dry) ∨ (p=«rabbi-meir» ∧ moist)

theorem split (m d : Prop) (h : reconciled «rava» m d) (k : reconciled «rabbi-meir» m d) : ¬(m ↔ d) ∧ (d → m) := by
  have distinct : «rava» ≠ «rabbi-meir» := by decide
  unfold reconciled at *
  grind

theorem unique (m d x y : Prop) (h : reconciled «rava» m d) (k : reconciled «rabbi-meir» m d)
    (z : reconciled «rava» x y) (w : reconciled «rabbi-meir» x y) : (m ↔ x) ∧ (d ↔ y) := by
  have distinct : «rava» ≠ «rabbi-meir» := by decide
  unfold reconciled at *
  grind

end Talmud.PepperMoisture
