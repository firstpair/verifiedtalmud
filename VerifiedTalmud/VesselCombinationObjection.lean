import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:2:5. Mattaniah adduces offerings in several vessels that still fall under vessel combination.
MODEL: Test the universal inference from combination to a single vessel on a candidate example. Do not settle the fistful question.
-/
namespace Talmud.VesselCombinationObjection
open Catalog

def test (v : Person) (count : Nat) (combines : Prop) := v=«rebbi-mattaniah» ∧ combines ∧ ¬(combines → count≤1)

theorem criterion (n : Nat) (c : Prop) :
    test «rebbi-mattaniah» n c ↔ c ∧ 2≤n := by
  simp [test] at * <;> grind

theorem boundary (n m : Nat) (c : Prop) (_h : test «rebbi-mattaniah» n c) (_k : 0<m) :
    ¬test «rebbi-mattaniah» (n-m) c ↔ n≤m+1 := by
  simp [test] at * <;> grind

end Talmud.VesselCombinationObjection
