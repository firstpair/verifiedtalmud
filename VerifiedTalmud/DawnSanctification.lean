import VerifiedTalmud.Catalog

namespace Talmud.DawnSanctification
open Catalog
set_option autoImplicit false

def withinPeriod (p : Person) (c d t : Nat) := p=«abaye» ∧ (c≤t ∧ t<d)

theorem move (c d t k : Nat) (x : withinPeriod «abaye» c d t) : withinPeriod «abaye» c d (t+k) ↔ k<d-t := by
  unfold withinPeriod at *
  grind

theorem common (c d a b : Nat) (h : c≤a) (k : b≤d) : ((withinPeriod «abaye» c d a ∧ withinPeriod «abaye» a b a) ↔ a<b) ∧ (∀ t : Nat, withinPeriod «abaye» a b t → withinPeriod «abaye» c d t) := by
  unfold withinPeriod at *
  grind

end Talmud.DawnSanctification
