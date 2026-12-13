import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 21b:17-20. Rava distinguishes the scholars of Scripture, Mishnah and Gemara in the vineyard interpretation.
MODEL: Compare possible numbers of learners without assuming disjoint groups. Count learners in one, two or three disciplines.
-/
namespace Talmud.VineyardLearningOverlap
open Catalog

def test (v : Person) (a b c m : Nat) := v=«rava» ∧ (m=a+2*b+3*c)

theorem criterion (a b c m : Nat) (h : test «rava» a b c m) :
    m-(a+b+c)=b+2*c ∧ (m=a+b+c ↔ b+c=0) := by
  simp [test] at * <;> grind

theorem boundary (a b c m : Nat) (h : test «rava» a b c m) :
    m≤3*(a+b+c) ∧ (m=3*(a+b+c) ↔ a+b=0) := by
  simp [test] at * <;> grind

end Talmud.VineyardLearningOverlap
