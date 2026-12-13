import VerifiedTalmud.Catalog

namespace Talmud.SimpleDinarBudget
open Catalog
set_option autoImplicit false

def fits (p : Person) (b : Nat) (s : Prop) := p=«abaye» ∧ ((s ∧ 50≤b) ∨ (¬s ∧ 400≤b))

theorem band (b : Nat) : (fits «abaye» b True ∧ ¬fits «abaye» b False) ↔ 50≤b ∧ b<400 := by
  unfold fits at *
  grind

theorem increase (b k : Nat) (h : fits «abaye» b True) (t : ¬fits «abaye» b False) : (fits «abaye» (b+k) False ↔ 400-b≤k) ∧ 400-b≤350 := by
  unfold fits at *
  grind

end Talmud.SimpleDinarBudget
