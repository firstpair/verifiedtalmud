import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 44b:13. Rabbi Meir’s three-year formula is contrasted with the Sages’ added day and a year-boundary interpretation is proposed.
MODEL: Compare only the literal arithmetic readings on a common completed-years calendar. Let t be the completion point in days. Do not presume the academy’s calendar interpretation coincides with that reading.
-/
namespace Talmud.CompletedYearWording
open Catalog

def test (v : Person) (t d : Nat) := v=«rabbi-meir» ∧ (t≤d)

theorem criterion (t d : Nat) :
    (test «rabbi-meir» t d ∧ ¬(t+1≤d)) ↔ d=t := by
  simp [test] at * <;> grind

theorem boundary (t d k : Nat) (h : d<t) :
    (test «rabbi-meir» t (d+k) ∧ ¬(t+1≤d+k)) ↔ k=t-d := by
  simp [test] at * <;> grind

end Talmud.CompletedYearWording
