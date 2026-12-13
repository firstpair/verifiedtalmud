import VerifiedTalmud.Catalog

namespace Talmud.BoundaryStrip
open Catalog
set_option autoImplicit false

def acquired (p : Person) (early embedded important : Prop) :=
  p = «rava» ∧ ((early ∧ (embedded ∨ ¬important)) ∨ (¬early ∧ embedded ∧ ¬important))

theorem split (e i : Prop) :
    (acquired «rava» True e i ∧ ¬acquired «rava» False e i) ↔ (e ↔ i) := by
  unfold acquired at *
  grind

theorem unanimous (e i : Prop) :
    (∀ version : Prop, acquired «rava» version e i) ↔ e ∧ ¬i := by
  constructor
  · intro h
    simpa [acquired] using h False
  · intro h v
    unfold acquired
    grind

end Talmud.BoundaryStrip
