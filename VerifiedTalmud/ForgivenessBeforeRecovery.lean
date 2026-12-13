import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 41a:3. Alexandri reports Ḥiyya bar Abba’s aggadic claim of forgiveness before recovery.
MODEL: Interpret the claim as a necessary condition only. Represent two groups of offenses by their latest forgiveness dates, allowing completion on the same day.
-/
namespace Talmud.ForgivenessBeforeRecovery
open Catalog

def test (v : Person) (first second recovery : Nat) := v=«rabbi-chiyya-b-abba» ∧ first≤recovery ∧ second≤recovery

theorem criterion (a b r : Nat) :
    test «rabbi-chiyya-b-abba» a b r ∧ (∀ d, test «rabbi-chiyya-b-abba» a b d → r≤d) ↔ r=max a b := by
  constructor
  · rintro ⟨h,k⟩
    have := k (max a b) (by simp [test] <;> omega)
    simp [test] at * <;> omega
  · intro h
    subst r
    simp [test] <;> grind

theorem boundary (a b r k : Nat) (_h : test «rabbi-chiyya-b-abba» a b r) :
    test «rabbi-chiyya-b-abba» (a+k) b r ↔ k≤r-a := by
  simp [test] at * <;> grind

end Talmud.ForgivenessBeforeRecovery
