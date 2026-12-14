import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 2:1:4. The contrasting three-day oaths distinguish immediate response from waiting for a breach.
MODEL: Model the no-food branch by an actual meal strictly within three elapsed days, using equal subunits per day. Compare the no-sleep branch as immediate.
-/
namespace Talmud.OathViolationWindow
open Catalog

def test (s : Prop) (k n : Nat) := 0<k ∧ (s ∨ n<3*k)

theorem criterion (k n : Nat) (p : 0<k) :
    test True k n ∧ ¬test False k n ↔ 3*k≤n := by
  simp [test] at * <;> grind

theorem boundary (k n x : Nat) (h : test False k n) :
    test False k (n+x) ↔ x<3*k-n := by
  simp [test] at * <;> grind

end Talmud.OathViolationWindow
