import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:6:2. Zeira distinguishes the reports by habitual flight to the destination while Yose uses the possibility of bringing the person back.
MODEL: Compare the two historical reconciliations without presuming the conditions equivalent or identifying the disputed patronymic of Marinos.
-/
namespace Talmud.FlightReportConditions
open Catalog

def test (v : Person) (habitReading habitual possible : Prop) := v=«rav-zera» ∧ (habitReading ∧ habitual ∨ ¬habitReading ∧ possible)

theorem criterion (h p : Prop) :
    test «rav-zera» True h p ∧ ¬test «rav-zera» False h p ↔ h ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (h p : Prop) :
    (test «rav-zera» True h p ↔ test «rav-zera» False h p) ↔ (h ↔ p) := by
  simp [test] at * <;> grind

end Talmud.FlightReportConditions
