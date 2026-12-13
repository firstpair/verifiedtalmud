import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 3:4:1-2. The opening measure is three by three by three and the text computes twenty-seven stones.
MODEL: Compare three layers of capacity nine against the exact complete pile for a new quarry in one’s own field. Hold shape and stone size fixed and omit prior starts and neighboring property.
-/
namespace Talmud.QuarryArrangement
open Catalog

def test (a b c : Nat) := a≤9 ∧ b≤9 ∧ c≤9 ∧ 27≤a+b+c

theorem criterion (a b c : Nat) :
    test a b c ↔ a=9 ∧ b=9 ∧ c=9 := by
  simp [test] at * <;> grind

theorem boundary (a b c x y z : Nat) (q : test a b c) (h : x≤a) (i : y≤b) (j : z≤c) :
    27-((a-x)+(b-y)+(c-z))=x+y+z ∧ (test (a-x) (b-y) (c-z) ↔ x+y+z=0) := by
  simp [test] at * <;> grind

end Talmud.QuarryArrangement
