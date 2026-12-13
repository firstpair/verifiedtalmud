import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 5b:8. Rabbi Zeira proposes a restriction to cases lacking an observer. Rabbi Yaakov bar Idi rejects that narrowing as unnecessary.
MODEL: Compare the proposed readings of the prohibition only within this report.
-/
namespace Talmud.OversightQuestion
open Catalog

def test (v : Person) (observed : Prop) := v=«rabbi-yaakov-b-idi» ∨ ¬observed

theorem separate (o : Prop) :
    (test «rabbi-yaakov-b-idi» o ∧ ¬test «rav-zera» o) ↔ o := by
  simp [test,«rav-zera»,«rabbi-yaakov-b-idi»] at * <;> grind

theorem combined (a b : Prop) :
    ((test «rav-zera» a ∧ test «rav-zera» b) ↔ (test «rabbi-yaakov-b-idi» a ∧ test «rabbi-yaakov-b-idi» b)) ↔ ¬a ∧ ¬b := by
  simp [test,«rav-zera»,«rabbi-yaakov-b-idi»] at * <;> grind

end Talmud.OversightQuestion
