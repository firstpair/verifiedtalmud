import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:2:1. Rabbi Eliezer requires principal and fifth where Rabbi Yehoshua exempts the listed juices.
MODEL: Let the fifth be one fifth of the inclusive total and measure principal in multiples of four. Restrict to this assessment.
-/
namespace Talmud.JuiceAssessmentDifference
open Catalog

def test (v : Person) (x p : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ p=5*x ∨ v=«rabbi-yehoshua-b-hananyah» ∧ p=0

theorem criterion (x p q : Nat) (h : test «rabbi-eliezer-b-hyrcanus» x p) (r : test «rabbi-yehoshua-b-hananyah» x q) :
    p-q=4*x+x ∧ p-4*x=x := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (x p : Nat) (h : test «rabbi-eliezer-b-hyrcanus» x p) :
    test «rabbi-yehoshua-b-hananyah» x p ↔ x=0 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.JuiceAssessmentDifference
