import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 113b:8. Shmuel’s six deductions fit three occurrences by sharing one text and excluding two items lexically.
MODEL: Count one possible saving from grouping and at most two lexical exclusions. Other allocations are hypothetical controls.
-/
namespace Talmud.ThreeOccurrences
open Catalog

def test (v : Person) (group lexical : Nat) := v=«shmuel-(amora)» ∧ group≤1 ∧ lexical≤2 ∧ 6-group-lexical≤3

theorem forced (a b : Nat) :
    test «shmuel-(amora)» a b ↔ a=1 ∧ b=2 := by
  simp [test] at * <;> omega

theorem shortage (a b x y : Nat) (h : test «shmuel-(amora)» a b) (k : x≤a) (j : y≤b) :
    6-(a-x)-(b-y)=3+x+y := by
  simp [test] at * <;> omega

end Talmud.ThreeOccurrences
