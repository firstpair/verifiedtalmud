import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 86b:10. Rabbi Yosei bar Yehuda distinguishes the first three transgressions from the fourth.
MODEL: Number only the four stated occurrences. Study a run from its first occurrence through a specified last one, without claims about later events.
-/
namespace Talmud.ForgivenessFirstFour
open Catalog

def test (v : Person) (first last : Nat) := v=«rabbi-yose-b-yehudah» ∧ 1≤first ∧ first≤last ∧ last≤3

theorem criterion (f l : Nat) (h : test «rabbi-yose-b-yehudah» f l) :
    ¬test «rabbi-yose-b-yehudah» f (l+1) ↔ l=3 := by
  simp [test] at * <;> grind

theorem boundary (f l k : Nat) (h : test «rabbi-yose-b-yehudah» f l) (q : l+k≤4) :
    ¬test «rabbi-yose-b-yehudah» f (l+k) ↔ k=4-l := by
  simp [test] at * <;> grind

end Talmud.ForgivenessFirstFour
