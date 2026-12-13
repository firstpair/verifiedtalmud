import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 24a:8-10. Rava and Rav Huna bar Hinnana report different boundaries for Rav Nahman’s dispute about offspring.
MODEL: The switch selects Rava’s report. Record whether the mother was already consecrated and whether the strict side is being consulted. Test permission under the two reports.
-/
namespace Talmud.OffspringStatusReports
open Catalog

def test (v w : Person) (r m s : Prop) := v=«rava» ∧ w=«rav-nachman-b-yaakov» ∧ ((r ∧ (¬m ∨ ¬s)) ∨ (¬r ∧ ¬m ∧ ¬s))

theorem criterion (m s : Prop) :
    test «rava» «rav-nachman-b-yaakov» True m s ∧ ¬test «rava» «rav-nachman-b-yaakov» False m s ↔ (m ↔ ¬s) := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (r m : Prop) :
    test «rava» «rav-nachman-b-yaakov» r m False ∧ ¬test «rava» «rav-nachman-b-yaakov» r m True ↔ (m ↔ r) := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.OffspringStatusReports
