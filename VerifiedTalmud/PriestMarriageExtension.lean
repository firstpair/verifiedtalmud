import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:6:1. Rabbi Yose and Rabbi Shimon extend teruma eligibility to the second priestly marriage category.
MODEL: Hold other qualifications fixed and count additional eligible wives beyond the first category. The two named authorities agree.
-/
namespace Talmud.PriestMarriageExtension
open Catalog

def test (v : Person) (first second covered : Nat) := (v=«rabbi-yose-b-chalafta» ∨ v=«shimon-bar-yochai») ∧ covered=first+second

theorem criterion (f s a b : Nat) (h : test «rabbi-yose-b-chalafta» f s a) (k : test «shimon-bar-yochai» f s b) :
    a=b ∧ a-f=s := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (f s a b : Nat) (h : test «rabbi-yose-b-chalafta» f s a) :
    test «shimon-bar-yochai» f (s+b) a ↔ b=0 := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

end Talmud.PriestMarriageExtension
