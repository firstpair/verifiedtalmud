import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:1:15. Rabbi Yehuda adds prohibition of benefit, karet and a time limit to his proposed analogy from leftover offerings.
MODEL: Measure the number of successive criteria met, starting with forbidden consumption. The four counterexamples meet one through four respectively under the positions stated. A counterexample also requires that burning is not obligatory.
-/
namespace Talmud.LeavenAnalogyRefinements
open Catalog

def test (v : Person) (b : Prop) (n c : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (1≤n ∧ n≤4 ∧ n≤c ∧ ¬b)

theorem criterion (n : Nat) (h : 1≤n) (q : n≤4) :
    test «rabbi-yehudah-b-ilai» False n 4 ∧ (n=4 ↔ ¬test «rabbi-yehudah-b-ilai» False n 3) := by
  simp [test] at * <;> grind

theorem boundary (n c : Nat) (h : test «rabbi-yehudah-b-ilai» False n c) (q : n<4) :
    ¬test «rabbi-yehudah-b-ilai» False (n+1) c ↔ c=n := by
  simp [test] at * <;> grind

end Talmud.LeavenAnalogyRefinements
