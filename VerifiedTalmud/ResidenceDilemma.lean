import VerifiedTalmud.Catalog

namespace Talmud.ResidenceDilemma
open Catalog
set_option autoImplicit false

def test (p : Person) (s a b : Prop) := p=«abaye» ∧ ((a ↔ s) ∧ (b ↔ s))

theorem impossible (s : Prop) : ¬(test «abaye» s False True) ∧ ¬(test «abaye» s True False) := by
  unfold test at *
  grind

theorem meir (s : Prop) (x : test «abaye» s True True) : s ∧ ¬(test «abaye» False True True) := by
  unfold test at *
  grind

end Talmud.ResidenceDilemma
