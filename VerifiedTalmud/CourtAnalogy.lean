import VerifiedTalmud.Catalog

namespace Talmud.CourtAnalogy
open Catalog
set_option autoImplicit false

def analogy (p : Person) (d r : Prop) := p=«rabbi-shimon-b-lakish» ∧ (d ∧ ¬r)

theorem asymmetry (d r : Prop) (h : analogy «rabbi-shimon-b-lakish» d r) : ¬(d → r) ∧ ¬(d ↔ r) := by
  unfold analogy at *
  grind

theorem court (d r : Prop) (n : Nat) (h : analogy «rabbi-shimon-b-lakish» d r) (k : d → n=71) : n>23 ∧ ¬(n=71 → r) := by
  unfold analogy at *
  grind

end Talmud.CourtAnalogy
