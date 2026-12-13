import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:9:4. Jericho’s defense distinguishes dedicating timber alone from dedicating growth.
MODEL: Hold the rule for growth of dedicated property fixed and vary whether the underlying dedication includes fruit.
-/
namespace Talmud.SycamoreDedicationScope
open Catalog

def test (timber fruit own : Prop) := fruit ∨ timber ∧ own

theorem criterion (t f : Prop) :
    test t f True ∧ ¬test t f False ↔ t ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f o : Prop) :
    test True f o ∧ ¬test False f o ↔ o ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.SycamoreDedicationScope
