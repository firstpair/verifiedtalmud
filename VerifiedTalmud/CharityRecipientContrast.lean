import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 9b:11. Rav Nahman bar Yitzhak describes deserving recipients and Rabbah interprets Jeremiah’s prayer as an appeal for the opposite.
MODEL: For a completed act compare the intended combinations of recipient and reward in the two homilies. These concern different givers and do not define a general rule of entitlement.
-/
namespace Talmud.CharityRecipientContrast
open Catalog

def test (v : Person) (d r : Prop) := v=«rav-nahman-b-yitzhak» ∧ d ∧ r ∨ v=«rabbah-b-nachmani» ∧ ¬d ∧ ¬r

theorem criterion (d r : Prop) :
    (test «rav-nahman-b-yitzhak» d r ∨ test «rabbah-b-nachmani» d r) ↔ (d ↔ r) := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (d r : Prop) (h : test «rav-nahman-b-yitzhak» d r) :
    ¬test «rabbah-b-nachmani» (¬d) r ∧ ¬test «rabbah-b-nachmani» d (¬r) ∧ test «rabbah-b-nachmani» (¬d) (¬r) := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.CharityRecipientContrast
