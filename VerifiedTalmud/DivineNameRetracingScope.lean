import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 54b:16-18. Rabbi Yehuda’s retracing solution for one divine name is distinguished from retracing names throughout a scroll.
MODEL: Count flawed occurrences and total occurrences. Track only the explicit single-instance remedy versus the scroll-wide objection, with at least two names. Intermediate cases are left open.
-/
namespace Talmud.DivineNameRetracingScope
open Catalog

def test (v : Person) (f n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (1<n ∧ 0<f ∧ f≤n ∧ (f=1 ∨ f=n))

theorem criterion (f n : Nat) (h : test «rabbi-yehudah-b-ilai» f n) :
    (f≠1 ↔ n-f=0) ∧ (f=1 ↔ 0<n-f) := by
  simp [test] at * <;> grind

theorem boundary (f n : Nat) (h : 1<n) (q : 0<f) (k : f≤n) :
    ¬test «rabbi-yehudah-b-ilai» f n ↔ 1<f ∧ 0<n-f := by
  simp [test] at * <;> grind

end Talmud.DivineNameRetracingScope
