import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 43b:13. Rav Sheshet distinguishes garment and body and Rav Pappa’s hair classification is transmitted both ways.
MODEL: Within the stated marketplace concern model a garment application or a hair application counted as garment. Compare results without settling which report is preferred.
-/
namespace Talmud.HairScentReports
open Catalog

def test (v w : Person) (g h r : Prop) := v=«rav-sheshet» ∧ w=«rav-pappa» ∧ (g ∨ h ∧ r)

theorem criterion (g h : Prop) :
    (test «rav-sheshet» «rav-pappa» g h True ∧ ¬test «rav-sheshet» «rav-pappa» g h False) ↔ h ∧ ¬g := by
  simp [test,«rav-sheshet»,«rav-pappa»] at * <;> grind

theorem boundary (g h r : Prop) (q : test «rav-sheshet» «rav-pappa» g h r) :
    (test «rav-sheshet» «rav-pappa» g h (¬r) ↔ g) ∧ (¬g → h ∧ r) := by
  simp [test,«rav-sheshet»,«rav-pappa»] at * <;> grind

end Talmud.HairScentReports
