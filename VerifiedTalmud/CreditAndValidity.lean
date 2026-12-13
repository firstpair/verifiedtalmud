import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 2a:5. Rava’s example blocks a second improper designation despite the first. The meal offering remains fit without discharging the owner.
MODEL: Fix the first deviation and test whether the continuing obligation of correct designation has been respected.
-/
namespace Talmud.CreditAndValidity
open Catalog

def test (v : Person) (credited fit properNext : Prop) := v=«rava» ∧ ¬credited ∧ fit ∧ properNext

theorem falseImplication (c f p : Prop) (h : test «rava» c f p) :
    ¬(f → c) ∧ ¬test «rava» c f (¬p) := by
  simp [test] at * <;> grind

theorem independent (c f : Prop) :
    (test «rava» c f True ∧ ¬test «rava» c f False) ↔ f ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.CreditAndValidity
