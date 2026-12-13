import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62b:8. A marriage arrangement with Rabbi Yose ben Zimra’s household is revised from twelve years of prior study to six and then marriage first.
MODEL: The name marks the household, not a speaker. Compare proposed delays before marriage, taking marriage first as zero delay rather than cancellation of study.
-/
namespace Talmud.StudyBeforeMarriageDelays
open Catalog

def test (v : Person) (d : Nat) := v=«rebbi-yose-b-zemina» ∧ (d=12 ∨ d=6 ∨ d=0)

theorem criterion (d x : Nat) (q : test «rebbi-yose-b-zemina» d) (h : test «rebbi-yose-b-zemina» x) (s : d<x) :
    x-d=6 ∨ x-d=12 := by
  simp [test] at * <;> omega

theorem boundary (d x y : Nat) (q : test «rebbi-yose-b-zemina» d) (h : test «rebbi-yose-b-zemina» x) (k : test «rebbi-yose-b-zemina» y) (s : d<x) (r : x<y) :
    d=0 ∧ y=12 ∧ x-d=y-x := by
  simp [test] at * <;> omega

end Talmud.StudyBeforeMarriageDelays
