import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 5:4:3. Ḥisda reconciles opposing rulings by distinguishing disqualification through leavening itself from an independent defect.
MODEL: Model the causal contrast by removing leavening and checking whether invalidity survives. Assume only those two grounds.
-/
namespace Talmud.LeaveningCausality
open Catalog

def test (v : Person) (leaven independent : Prop) := v=«rav-chisda» ∧ (leaven ∨ independent) ∧ ¬independent

theorem criterion (l i : Prop) :
    test «rav-chisda» l i ↔ l ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (l i : Prop) :
    test «rav-chisda» l False ∧ ¬test «rav-chisda» l i ↔ l ∧ i := by
  simp [test] at * <;> grind

end Talmud.LeaveningCausality
