import VerifiedTalmud.Catalog

namespace Talmud.ReturnedParts
open Catalog
set_option autoImplicit false

def analogy (p : Person) (i e : Prop) := p=«ulla» ∧ ((i ∨ e) ∧ ¬i)

theorem separate (i e : Prop) : (analogy «ulla» i e ∧ ¬ analogy «ulla» e i) ↔ e ∧ ¬i := by
  unfold analogy at *
  grind

theorem mixed (i e : Prop) : (analogy «ulla» False e ∧ ¬ analogy «ulla» i e) ↔ e ∧ i := by
  unfold analogy at *
  grind

end Talmud.ReturnedParts
