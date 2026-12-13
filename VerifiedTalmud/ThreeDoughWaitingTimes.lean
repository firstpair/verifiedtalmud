import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 48b:7-9. Rabban Gamliel’s simultaneous kneading and serial baking are tested against Rabbi Akiva’s warning about differences.
MODEL: Assume three batches ready together, one oven, immediate serial starts and variable positive durations x and y for the first two bakes. Compare all waits against a hypothetical common limit t, not a stated leavening time.
-/
namespace Talmud.ThreeDoughWaitingTimes
open Catalog

def test (v w : Person) (x y t : Nat) := v=«rabban-gamliel» ∧ w=«rabbi-akiva» ∧ (0<x ∧ 0<y ∧ x≤t ∧ x+y≤t)

theorem criterion (x y t : Nat) (h : 0<x) (q : x≤t) (r : 0<y) :
    test «rabban-gamliel» «rabbi-akiva» x y t ↔ y≤t-x := by
  simp [test,«rabban-gamliel»,«rabbi-akiva»] at * <;> omega

theorem boundary (x y t : Nat) (h : test «rabban-gamliel» «rabbi-akiva» x y t) :
    test «rabban-gamliel» «rabbi-akiva» y x t ∧ ¬test «rabban-gamliel» «rabbi-akiva» x (t+1-x) t := by
  simp [test,«rabban-gamliel»,«rabbi-akiva»] at * <;> omega

end Talmud.ThreeDoughWaitingTimes
