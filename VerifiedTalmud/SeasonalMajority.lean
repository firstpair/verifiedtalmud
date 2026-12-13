import VerifiedTalmud.Catalog

namespace Talmud.SeasonalMajority
open Catalog
set_option autoImplicit false

def season (p : Person) (n : Nat) := p=«shmuel-(amora)» ∧ 16≤n

theorem majority (n : Nat) : season «shmuel-(amora)» n ↔ 30<2*n := by
  unfold season at *
  grind

theorem shift (n k : Nat) (x : ¬season «shmuel-(amora)» n) : season «shmuel-(amora)» (n+k) ↔ 16-n≤k := by
  unfold season at *
  grind

end Talmud.SeasonalMajority
