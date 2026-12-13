import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 29b:4. Samuel’s report about beer is challenged from Rabbi Yose’s colored water example.
MODEL: Compare each substance separately against a three-log minimum for disqualification. Use quarter-log units for subdivision and do not infer that different liquids combine.
-/
namespace Talmud.ThreeLogEquivalence
open Catalog

def test (v : Person) (x y : Nat) := v=«shmuel-(amora)» ∧ 12≤x ∨ v=«rabbi-yose-b-chalafta» ∧ 12≤y

theorem criterion (x y : Nat) (q : test «shmuel-(amora)» x y) (h : x≤y) :
    test «rabbi-yose-b-chalafta» x y ∧ ¬test «rabbi-yose-b-chalafta» x 11 := by
  simp [test,«shmuel-(amora)»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (x y k : Nat) (h : ¬test «rabbi-yose-b-chalafta» x y) :
    test «shmuel-(amora)» (y+k) y ↔ 12-y≤k ∧ 0<k := by
  simp [test,«shmuel-(amora)»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ThreeLogEquivalence
