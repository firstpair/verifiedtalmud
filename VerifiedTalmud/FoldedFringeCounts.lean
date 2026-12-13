import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 42a:11-12. Rav Aḥa folds four strings before insertion. The next report starts with eight unfolded strings.
MODEL: Count strands entering the opening only. Compare multiset totals allowing some strings to be unfolded.
-/
namespace Talmud.FoldedFringeCounts
open Catalog

def test (v : Person) (folded single : Nat) := v=«rav-aha-b-yaakov» ∧ 2*folded+single=8

theorem criterion (f s : Nat) (h : test «rav-aha-b-yaakov» f s) :
    f≤4 ∧ s=2*(4-f) := by
  simp [test] at * <;> grind

theorem boundary (f s a b : Nat) (h : test «rav-aha-b-yaakov» f s) (k : a≤f) :
    test «rav-aha-b-yaakov» (f-a) (s+b) ↔ b=2*a := by
  simp [test] at * <;> grind

end Talmud.FoldedFringeCounts
