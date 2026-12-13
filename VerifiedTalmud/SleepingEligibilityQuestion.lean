import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 4:5:3. Rav Naḥman bar Yaakov asks about extending Rabbi Yoḥanan ben Nuri’s sleeper rationale to conversion after dawn.
MODEL: Test the premise of eligibility had the person been awake at the fixing time. Do not decide the convert’s law from failure of the analogy.
-/
namespace Talmud.SleepingEligibilityQuestion
open Catalog

def test (v : Person) (c f d : Nat) := (v=«rav-nachman-b-yaakov» ∨ v=«rabbi-yohanan-b-nuri») ∧ c≤f ∧ f≤d

theorem criterion (c f d : Nat) (h : f≤d) (k : d<c) :
    ¬test «rav-nachman-b-yaakov» c f d ∧ ¬test «rabbi-yohanan-b-nuri» c f d := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yohanan-b-nuri»] at * <;> grind

theorem boundary (c f d k : Nat) (h : f≤d) :
    test «rabbi-yohanan-b-nuri» (c-k) f d ↔ c-f≤k := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yohanan-b-nuri»] at * <;> grind

end Talmud.SleepingEligibilityQuestion
