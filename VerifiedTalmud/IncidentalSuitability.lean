import VerifiedTalmud.Catalog

namespace Talmud.IncidentalSuitability
open Catalog
set_option autoImplicit false

def analogy (p : Person) (s i b a : Prop) := p=«rav-aha-b-yaakov» ∧ (s ∧ ¬i ∧ (¬i → b) ∧ (b → a))

theorem counter (s i b a : Prop) (h : analogy «rav-aha-b-yaakov» s i b a) : a ∧ ¬(s → ¬a) := by
  unfold analogy at *
  grind

theorem boundary (s i b a : Prop) (h : analogy «rav-aha-b-yaakov» s i b a) (q : Prop) (k : q ∧ s → ¬a) : ¬q ∧ ¬i := by
  unfold analogy at *
  grind

end Talmud.IncidentalSuitability
