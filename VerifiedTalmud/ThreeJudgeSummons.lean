import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 8a:9. Rava distinguishes an ordinary day from a designated court day for a messenger speaking for three judges.
MODEL: Restrict to the quoted one-name and three-name cases and test sufficiency of attribution.
-/
namespace Talmud.ThreeJudgeSummons
open Catalog

def test (v : Person) (d : Prop) (n : Nat) := v=«rava» ∧ (n=3 ∨ (d ∧ n=1))

theorem criterion (n : Nat) :
    test «rava» True n ∧ ¬test «rava» False n ↔ n=1 := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (n m : Nat) (h : test «rava» d n) (q : test «rava» d m) (k : n≠m) :
    d ∧ n+m=4 := by
  simp [test] at * <;> grind

end Talmud.ThreeJudgeSummons
