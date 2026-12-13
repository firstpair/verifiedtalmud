import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 60b:12-13. Rav’s timing condition governs whether two other women can rely on a positive examination.
MODEL: Hold the positive finding fixed and exclude independent grounds for attribution. Use the last qualifying tick as cutoff.
-/
namespace Talmud.PromptExamination
open Catalog

def test (v : Person) (delay limit : Nat) := v=«rav» ∧ delay≤limit

theorem window (a b c : Nat) (h : test «rav» a c) :
    ¬test «rav» (a+b) c ↔ c-a<b := by
  simp [test] at * <;> omega

theorem common (a b c : Nat) :
    test «rav» (max a b) c ↔ test «rav» a c ∧ test «rav» b c := by
  simp [test] at * <;> omega

end Talmud.PromptExamination
