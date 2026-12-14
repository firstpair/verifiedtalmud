import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 56a:14. Abaye’s reading is contrasted with Rabbi Yirmeya’s restriction of the receipt to the document.
MODEL: Test the explanation in terms of either actual risk of loss or extension of the general decree. The special receipt has no independent loss concern in the translation.
-/
namespace Talmud.ReceiptScope
open Catalog

def test (v : Person) (i g r : Prop) := (v=«abaye» ∧ ¬r ∨ v=«rabbi-yirmeyah» ∧ ¬r ∧ (g → i))

theorem criterion (i g r : Prop) :
    test «abaye» i g r ∧ ¬test «rabbi-yirmeyah» i g r ↔ ¬r ∧ g ∧ ¬i := by
  simp [test,«abaye»,«rabbi-yirmeyah»] at * <;> grind

theorem boundary (i g r : Prop) (h : test «abaye» i g r) :
    test «rabbi-yirmeyah» True g r ∧ (test «rabbi-yirmeyah» i g r ↔ i ∨ ¬g) := by
  simp [test,«abaye»,«rabbi-yirmeyah»] at * <;> grind

end Talmud.ReceiptScope
