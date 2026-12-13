import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 6:6:1. The first view starts garment impurity on leaving the courtyard. Shimon requires ignition of a majority.
MODEL: Represent portions in integer units after departure. Compare the two onsets, with the first condition assumed for later stages.
-/
namespace Talmud.CourtyardExitAndMajority
open Catalog

def test (v : Person) (laterRule exited : Prop) (affected total : Nat) := v=«shimon-bar-yochai» ∧ exited ∧ (laterRule → total<2*affected)

theorem criterion (e : Prop) (a t : Nat) :
    test «shimon-bar-yochai» False e a t ∧ ¬test «shimon-bar-yochai» True e a t ↔ e ∧ 2*a≤t := by
  simp [test] at * <;> grind

theorem boundary (e : Prop) (a t : Nat) :
    test «shimon-bar-yochai» True e (a+1) t ∧ ¬test «shimon-bar-yochai» True e a t ↔ e ∧ a=t/2 := by
  by_cases h : e <;> simp [test,h] <;> omega

end Talmud.CourtyardExitAndMajority
