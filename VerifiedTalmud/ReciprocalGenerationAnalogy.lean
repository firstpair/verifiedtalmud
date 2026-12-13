import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 2:4:7. Rabbi Ḥuna carries the three-generation depth upward and the marriage condition downward by analogy.
MODEL: Count the focal generation as first and take the two transfers as premises. Ignore other restrictions and later extensions by decree.
-/
namespace Talmud.ReciprocalGenerationAnalogy
open Catalog

def test (v : Person) (level : Nat) (marriage : Prop) := v=«rebbi-huna» ∧ 1≤level ∧ level≤3 ∧ marriage

theorem criterion (d n : Nat) (m : Prop) (h : test «rebbi-huna» d m) :
    test «rebbi-huna» (d+n) m ↔ n≤3-d := by
  simp [test] at * <;> grind

theorem boundary (d e : Nat) (m : Prop) (h : test «rebbi-huna» d m) (k : test «rebbi-huna» e m) :
    test «rebbi-huna» (d+e-1) m ↔ d+e≤4 := by
  simp [test] at * <;> grind

end Talmud.ReciprocalGenerationAnalogy
