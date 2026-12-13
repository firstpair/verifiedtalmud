import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 28a:9-10. Rav Nahman clarifies Rav Huna by separating concern after a hand appeared from granting the subsequent days of purity.
MODEL: After the hand incident, hold concern fixed. Compare the necessary majority condition using an abstract integral measure of the whole. This is not a medical or practical criterion.
-/
namespace Talmud.EmergenceThresholdDistinction
open Catalog

def test (v w : Person) (x n : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rav-huna» ∧ (x≤n ∧ n<2*x)

theorem criterion (x n : Nat) (h : test «rav-nachman-b-yaakov» «rav-huna» x n) :
    n-x<x ∧ ¬test «rav-nachman-b-yaakov» «rav-huna» (n-x) n := by
  simp [test,«rav-nachman-b-yaakov»,«rav-huna»] at * <;> omega

theorem boundary (x n : Nat) (h : x≤n) (q : ¬test «rav-nachman-b-yaakov» «rav-huna» x n) :
    ¬test «rav-nachman-b-yaakov» «rav-huna» (n-x) n ↔ n=2*x := by
  simp [test,«rav-nachman-b-yaakov»,«rav-huna»] at * <;> omega

end Talmud.EmergenceThresholdDistinction
