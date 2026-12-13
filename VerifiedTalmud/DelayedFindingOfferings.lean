import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 17b:19. The delayed finding is assigned to Rabbi Eliezer’s provisional offering view.
MODEL: Contrast immediate and delayed evidence using a common observation time. Track the provisional rather than the definite route.
-/
namespace Talmud.DelayedFindingOfferings
open Catalog

def test (v : Person) (t f : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (t<f)

theorem criterion (t f k : Nat) (q : test «rabbi-eliezer-b-hyrcanus» t f) :
    (test «rabbi-eliezer-b-hyrcanus» (t+k) f ↔ k<f-t) ∧ test «rabbi-eliezer-b-hyrcanus» (t+k) (f+k) := by
  simp [test] at * <;> grind

theorem boundary (t f u : Nat) (q : t≤f) (h : f≤u) :
    test «rabbi-eliezer-b-hyrcanus» t u ↔ test «rabbi-eliezer-b-hyrcanus» t f ∨ test «rabbi-eliezer-b-hyrcanus» f u := by
  simp [test] at * <;> grind

end Talmud.DelayedFindingOfferings
