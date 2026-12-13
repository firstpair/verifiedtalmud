import VerifiedTalmud.Catalog

namespace Talmud.FirstSevenDays
open Catalog
set_option autoImplicit false

def overlap (p : Person) (d : Nat) := p=«shmuel-(amora)» ∧ (1≤d ∧ d≤7 ∧ d≤30)

theorem conflict (d : Nat) (x : 1≤d) (y : d≤30) : ¬overlap «shmuel-(amora)» d ↔ d≥8 := by
  unfold overlap at *
  grind

theorem boundary (d : Nat) (h : overlap «shmuel-(amora)» d) (k : ¬overlap «shmuel-(amora)» (d+1)) : d=7 ∧ d+1≤30 := by
  unfold overlap at *
  grind

end Talmud.FirstSevenDays
