import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:1:9. Rabbi Huna cites Reish Lakish’s resolution of the daughter case by prior marriage arranged by her father followed by divorce during minority.
MODEL: Compare the later case with the first union by dates of prior marriage, divorce, subsequent union and majority. Check chronology only, assuming continued minority at repudiation.
-/
namespace Talmud.DaughterStatusTransition
open Catalog

def test (v : Person) (first divorce later majority : Nat) := v=«rabbi-shimon-b-lakish» ∧ first<divorce ∧ divorce<later ∧ later<majority

theorem criterion (f l m : Nat) :
    (∃ d, test «rabbi-shimon-b-lakish» f d l m) ↔ f+2≤l ∧ l<m := by
  constructor
  · rintro ⟨d,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨f+1,by simp [test] <;> omega⟩

theorem boundary (f d l m j : Nat) (h : test «rabbi-shimon-b-lakish» f d l m) :
    test «rabbi-shimon-b-lakish» f d (l+j) m ↔ j<m-l := by
  simp [test] at * <;> grind

end Talmud.DaughterStatusTransition
