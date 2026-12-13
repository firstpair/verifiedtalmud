import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 3:4:2. Rabbi Yose ben Ḥanina reports that a visible defect before the festival does not suffice with expert permission only on the festival.
MODEL: Compare a visibility-only test with prior approval, assuming visibility precedes or coincides with expert permission and leaving actual use undecided.
-/
namespace Talmud.ExpertApprovalCutoff
open Catalog

def test (v : Person) (r : Prop) (x a f : Nat) := v=«rabbi-yose-b-chanina» ∧ (x<f ∧ (r → a<f))

theorem criterion (x a f : Nat) :
    test «rabbi-yose-b-chanina» False x a f ∧ ¬test «rabbi-yose-b-chanina» True x a f ↔ x<f ∧ f≤a := by
  simp [test] at * <;> grind

theorem boundary (x a f k : Nat) (h : test «rabbi-yose-b-chanina» False x a f) :
    test «rabbi-yose-b-chanina» True x a (f+k) ↔ a+1-f≤k := by
  simp [test] at * <;> grind

end Talmud.ExpertApprovalCutoff
