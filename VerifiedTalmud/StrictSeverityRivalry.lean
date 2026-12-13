import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 3:9:4. Rabbi Yehuda bar Pazi’s claim about desecration stands beside a superlative for idolatry.
MODEL: Compare strict and weak readings of greatest severity on a common two-item ranking. No absolute ranking asserted.
-/
namespace Talmud.StrictSeverityRivalry
open Catalog

def test (v : Person) (d i : Nat) := v=«rabbi-yehudah-b-pazi» ∧ (i<d)

theorem criterion (d i : Nat) (h : test «rabbi-yehudah-b-pazi» d i) :
    ¬test «rabbi-yehudah-b-pazi» i d ∧ i+1≤d := by
  simp [test] at * <;> grind

theorem boundary (d i k : Nat) :
    ¬test «rabbi-yehudah-b-pazi» (d+k) (i+k) ∧ ¬test «rabbi-yehudah-b-pazi» i d ↔ d=i := by
  simp [test] at * <;> grind

end Talmud.StrictSeverityRivalry
