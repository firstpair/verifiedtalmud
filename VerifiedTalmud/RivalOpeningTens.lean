import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 59b:15-16. Rava uses two initial fours with six left to show the force of potential counting.
MODEL: Allocate the remaining six across the two openings. Track whether a ten is reached without resolving all remaining exemption details.
-/
namespace Talmud.RivalOpeningTens
open Catalog

def test (v : Person) (x y : Nat) := v=«rava» ∧ (x+y=6)

theorem criterion (x y : Nat) (h : test «rava» x y) :
    (10≤4+x ∨ 10≤4+y) ↔ x=0 ∨ y=0 := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (h : test «rava» x y) :
    (10≤4+x → 4+y=4) ∧ (4+x<10 ∧ 4+y<10 ↔ 0<x ∧ 0<y) := by
  simp [test] at * <;> grind

end Talmud.RivalOpeningTens
