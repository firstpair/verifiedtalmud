import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:9:21. Joshua ben Korḥa accepts successive observations. Rav reports agreement in specified classes including possession.
MODEL: Test the timing requirement alone, with distinct otherwise competent witnesses. The exception flag covers the two examples Rav names.
-/
namespace Talmud.SuccessiveWitnesses
open Catalog

def test (v : Person) (first second : Nat) (exception : Prop) := v=«rabbi-yehoshua-b-korha» ∨ v=«rav» ∧ (exception ∨ first=second)

theorem criterion (a b : Nat) (e : Prop) :
    test «rabbi-yehoshua-b-korha» a b e ∧ ¬test «rav» a b e ↔ ¬e ∧ a≠b := by
  simp [test,«rabbi-yehoshua-b-korha»,«rav»] at * <;> grind

theorem boundary (a b k : Nat) (e : Prop) (h : a<b) (n : ¬e) :
    test «rav» (a+k) b e ↔ k=b-a := by
  simp [test,«rabbi-yehoshua-b-korha»,«rav»] at * <;> grind

end Talmud.SuccessiveWitnesses
