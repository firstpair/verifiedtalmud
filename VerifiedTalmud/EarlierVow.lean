import VerifiedTalmud.Catalog

namespace Talmud.EarlierVow
open Catalog
set_option autoImplicit false

def oldVow (v d m : Nat) := (v<d ∧ d≤m)

theorem relative (v d m : Nat) (h : oldVow v d m) : v<m ∧ ¬ oldVow m d v := by
  unfold oldVow at *
  grind

theorem shift (v d m k : Nat) (x : oldVow v d m) : oldVow (v+k) d m ↔ k<d-v := by
  unfold oldVow at *
  grind

end Talmud.EarlierVow
