import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 58b:16. Rabbi Hanina ben Antigonus uses a split bean and Rav Nahman bar Yitzhak reports a lupine measure.
MODEL: Compare inclusive cutoffs in common area units. Do not assume a physical ordering or transfer between insect categories.
-/
namespace Talmud.AttributionSizeComparisons
open Catalog

def test (v : Person) (b l x : Nat) := (v=«rabbi-hanina-b-antigonos» ∧ x≤b) ∨ (v=«rav-nahman-b-yitzhak» ∧ x≤l)

theorem criterion (b l x : Nat) :
    test «rav-nahman-b-yitzhak» b l x ∧ ¬test «rabbi-hanina-b-antigonos» b l x ↔ b<x ∧ x≤l := by
  simp [test,«rabbi-hanina-b-antigonos»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (b l : Nat) :
    (∀ x : Nat, test «rabbi-hanina-b-antigonos» b l x ↔ test «rav-nahman-b-yitzhak» b l x) ↔ b=l := by
  constructor
  · intro h
    have u := h b
    have z := h l
    simp [test,«rabbi-hanina-b-antigonos»,«rav-nahman-b-yitzhak»] at * <;> grind
  · simp [test,«rabbi-hanina-b-antigonos»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.AttributionSizeComparisons
