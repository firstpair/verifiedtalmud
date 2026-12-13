import VerifiedTalmud.Catalog

namespace Talmud.ScatteringTest
open Catalog
set_option autoImplicit false

def analogy (p : Person) (b t s : Prop) := p=«rava» ∧ (b ∨ t ∧ s)

theorem throw (t s : Prop) : (analogy «rava» False t s ∧ ¬ analogy «rava» False t False) ↔ t ∧ s := by
  unfold analogy at *
  grind

theorem separate (b t : Prop) : (analogy «rava» b t True ∧ ¬ analogy «rava» b t False) ↔ ¬b ∧ t := by
  unfold analogy at *
  grind

end Talmud.ScatteringTest
