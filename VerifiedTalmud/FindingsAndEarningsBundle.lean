import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:2:4. Eliezer and Yehoshua differ over a husband’s rights to findings and earnings in the case of a minor.
MODEL: Count these two economic heads only and keep repudiation and vows outside the calculation.
-/
namespace Talmud.FindingsAndEarningsBundle
open Catalog

def test (v : Person) (findings wages transfer : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ transfer=0 ∨ v=«rabbi-yehoshua-b-hananyah» ∧ transfer=findings+wages

theorem criterion (f w t : Nat) :
    test «rabbi-eliezer-b-hyrcanus» f w t ∧ test «rabbi-yehoshua-b-hananyah» f w t ↔ t=0 ∧ f=0 ∧ w=0 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (f w : Nat) (_p : 0<f) (_q : 0<w) :
    ¬test «rabbi-eliezer-b-hyrcanus» f w f ∧ ¬test «rabbi-yehoshua-b-hananyah» f w f ∧ ¬test «rabbi-eliezer-b-hyrcanus» f w w ∧ ¬test «rabbi-yehoshua-b-hananyah» f w w := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.FindingsAndEarningsBundle
