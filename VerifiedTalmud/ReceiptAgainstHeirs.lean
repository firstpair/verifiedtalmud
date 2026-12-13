import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 174b:4-6. The guarantor’s written receipt can be read with an admission for Rav Huna son of Rav Yehoshua or as an enforceable instrument for Rav Pappa.
MODEL: Model sufficient explanations of the positive case only. Both require the receipt r. The first adds admission a while the second requires documentary force d.
-/
namespace Talmud.ReceiptAgainstHeirs
open Catalog

def test (v : Person) (r a d : Prop) := (v=«rav-huna-b-r-yehoshua» ∧ r ∧ a) ∨ (v=«rav-pappa» ∧ r ∧ d)

theorem criterion (r a d : Prop) (h : test «rav-huna-b-r-yehoshua» r a d ∨ test «rav-pappa» r a d) :
    (test «rav-huna-b-r-yehoshua» r a d ↔ test «rav-pappa» r a d) ↔ (a ↔ d) := by
  simp [test,«rav-huna-b-r-yehoshua»,«rav-pappa»] at * <;> grind

theorem boundary (a d : Prop) :
    test «rav-pappa» True a d ∧ ¬test «rav-huna-b-r-yehoshua» True a d ↔ d ∧ ¬a := by
  simp [test,«rav-huna-b-r-yehoshua»,«rav-pappa»] at * <;> grind

end Talmud.ReceiptAgainstHeirs
