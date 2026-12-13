import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43a:12. Rav Ashi challenges a report from Rav Pappa by appealing to possible alignment under movement. The corrected report agrees with him.
MODEL: Test only the reversal of the reported classifications in the two specified cases, with movement as the distinguishing variable.
-/
namespace Talmud.ReversedReport
open Catalog

def test (v : Person) (mobile corrected : Prop) := (v=«rav-ashi» ∧ mobile) ∨ (v=«rav-pappa» ∧ (mobile ↔ corrected))

theorem identify (m c : Prop) :
    (test «rav-ashi» m True ↔ test «rav-pappa» m c) ↔ c := by
  simp [test,«rav-ashi»,«rav-pappa»] at * <;> grind

theorem flip (c : Prop) :
    test «rav-pappa» True c ↔ ¬test «rav-pappa» False c := by
  simp [test,«rav-ashi»,«rav-pappa»] at * <;> grind

end Talmud.ReversedReport
