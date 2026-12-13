import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 34a:1. Rav Ashi explains why a rule is needed while the walls await dismantling.
MODEL: Test whether a sale could occur in that interval, not that it could vest irreversibly.
-/
namespace Talmud.InterimWall
open Catalog

def test (v : Person) (sale dismantle : Nat) := v=«rav-ashi» ∧ sale<dismantle

theorem delay (s d n : Nat) (h : test «rav-ashi» s d) :
    test «rav-ashi» (s+n) d ↔ n<d-s := by
  simp [test] at * <;> omega

theorem opening (s d n : Nat) :
    (¬test «rav-ashi» s d ∧ test «rav-ashi» s (d+n)) ↔ d≤s ∧ s-d<n := by
  simp [test] at * <;> omega

end Talmud.InterimWall
