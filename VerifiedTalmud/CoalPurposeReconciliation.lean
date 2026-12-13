import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 46b:8-10. The alternate report distinguishes Abaye from Rava at the altar and reconciles liability below by the purpose of removal.
MODEL: Limit inputs to remaining at the altar after designation, or removal below with or without that purpose. The last case without designation accounts for the other report. Unlisted cases are excluded, not rulings of exemption.
-/
namespace Talmud.CoalPurposeReconciliation
open Catalog

def test (v : Person) (t p : Prop) := ¬t ∧ ¬p ∨ t ∧ p ∧ v=«abaye»

theorem criterion (t p : Prop) :
    test «abaye» t p ∧ ¬test «rava» t p ↔ t ∧ p := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (t p : Prop) :
    test «abaye» t p ∧ test «rava» t p ↔ ¬t ∧ ¬p := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.CoalPurposeReconciliation
