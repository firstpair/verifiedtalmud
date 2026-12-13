import VerifiedTalmud.Catalog

namespace Talmud.CemeteryCount
open Catalog
set_option autoImplicit false

def report (p : Person) (e n : Nat) := p=«rav» ∧ (e=99 ∧ n=1)

theorem subgroup (e n x y : Nat) (h : report «rav» e n) (a : x ≤ e) (b : y ≤ n) (c : 3 ≤ x+y) : y < x ∧ x+y≤100 := by
  unfold report at *
  grind

theorem reassign (e n k : Nat) (h : report «rav» e n) (b : k ≤ e) : (e-k ≤ n+k ↔ 49 ≤ k) := by
  unfold report at *
  grind

end Talmud.CemeteryCount
