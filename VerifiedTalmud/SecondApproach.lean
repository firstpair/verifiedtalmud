import VerifiedTalmud.Catalog

namespace Talmud.SecondApproach
open Catalog
set_option autoImplicit false

def test (p : Person) (i o r : Prop) := p=«abaye» ∧ (i ∧ ¬o ∧ (i → r))

theorem challenge (i o r : Prop) (x : test «abaye» i o r) : ¬(o ↔ r) ∧ ¬(r → o) := by
  unfold test at *
  grind

theorem distinction (i o r : Prop) (h : i ∧ ¬o) : (¬test «abaye» i o r ↔ ¬r) ∧ test «abaye» i o True := by
  unfold test at *
  grind

end Talmud.SecondApproach
