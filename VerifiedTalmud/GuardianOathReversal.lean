import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:4:1. Abba Shaul reverses the oath rule for guardians appointed by the court rather than the father.
MODEL: Compare counts under the two policies across disjoint appointments, assuming one oath per person subject to the rule.
-/
namespace Talmud.GuardianOathReversal
open Catalog

def test (v : Person) (f c t : Nat) := v=«abba-shaul» ∧ (t=c ∧ t≤f+c)

theorem criterion (f c t : Nat) (h : test «abba-shaul» f c t) :
    t+f=f+c ∧ (t=f ↔ f+c=2*t) := by
  simp [test] at * <;> grind

theorem boundary (f c t k : Nat) (h : test «abba-shaul» f c t) (q : k≤f) :
    test «abba-shaul» (f-k) (c+k) (t+k) ∧ f-k+(t+k)=f+c := by
  simp [test] at * <;> grind

end Talmud.GuardianOathReversal
