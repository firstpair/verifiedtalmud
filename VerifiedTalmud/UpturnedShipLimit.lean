import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 90b:3-4. Rav’s four-cubit concession is read as overturning the ship for coating, not habitation.
MODEL: Compare a four-cubit cap to the full usable length, with no decision about other structures.
-/
namespace Talmud.UpturnedShipLimit
open Catalog

def test (v : Person) (d x : Nat) := v=«rav» ∧ (x≤d ∧ x≤4)

theorem criterion (d x : Nat) :
    x≤d ∧ ¬test «rav» d x ↔ 4<x ∧ x≤d := by
  simp [test] at * <;> grind

theorem boundary (d x k : Nat) (h : test «rav» d x) :
    test «rav» d (x+k) ↔ k≤d-x ∧ k≤4-x := by
  simp [test] at * <;> grind

end Talmud.UpturnedShipLimit
