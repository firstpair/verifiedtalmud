import VerifiedTalmud.Catalog

namespace Talmud.CoinFloor
open Catalog
set_option autoImplicit false

def accepts (d v : Nat) := (0<d ∧ d≤v)

theorem difference (d v : Nat) (h : 0<d) : (accepts 1 v ∧ ¬accepts d v) ↔ 1≤v ∧ v<d := by
  unfold accepts at *
  grind

theorem whole (d a : Nat) (h : 0<d) : accepts d (8*a) ↔ d≤8*a ∧ (0<a ∧ accepts 1 (8*a)) := by
  unfold accepts at *
  grind

end Talmud.CoinFloor
