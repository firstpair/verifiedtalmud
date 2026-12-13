import VerifiedTalmud.Catalog

namespace Talmud.CandelabrumCount
open Catalog
set_option autoImplicit false

def lamps (p : Person) (n : Nat) := p=«abaye» ∧ (n=5 ∨ n=6 ∨ n=8)

theorem gap (n : Nat) (h : 5≤n) (k : n≤8) : ¬lamps «abaye» n ↔ n=7 := by
  unfold lamps at *
  grind

theorem jump (n : Nat) (h : lamps «abaye» n) (x : lamps «abaye» (n+2)) : n=6 ∧ ¬lamps «abaye» (n+1) := by
  unfold lamps at *
  grind

end Talmud.CandelabrumCount
