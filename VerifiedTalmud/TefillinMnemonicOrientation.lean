import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 66b:11. Rav Hama bar Gurya’s account has a directional mnemonic from Rav Nahman bar Yitzhak.
MODEL: Represent right by true for each of two positions. Test whether using opposite sides alone selects the order or also admits its reversal. This analyzes a mnemonic alone.
-/
namespace Talmud.TefillinMnemonicOrientation
open Catalog

def test (v w : Person) (a b : Prop) := v=«rav-hama-b-gurya» ∧ w=«rav-nahman-b-yitzhak» ∧ (a ∧ ¬b)

theorem criterion (a b : Prop) :
    (test «rav-hama-b-gurya» «rav-nahman-b-yitzhak» a b ∨ test «rav-hama-b-gurya» «rav-nahman-b-yitzhak» b a) ↔ (a ↔ ¬b) := by
  simp [test,«rav-hama-b-gurya»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (a b : Prop) (h : a ↔ ¬b) :
    (test «rav-hama-b-gurya» «rav-nahman-b-yitzhak» a b ↔ ¬b) ∧ ¬(test «rav-hama-b-gurya» «rav-nahman-b-yitzhak» a b ∧ test «rav-hama-b-gurya» «rav-nahman-b-yitzhak» b a) := by
  simp [test,«rav-hama-b-gurya»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.TefillinMnemonicOrientation
