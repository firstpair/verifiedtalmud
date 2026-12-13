import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 67b:6-7. Rav Pappa and Rav Huna son of Rav Yehoshua relate removal custom to creditor collection, a double share and sabbatical cancellation.
MODEL: Fix the mortgage type and represent each local rule by a flag. Cancellation concerns the debt while the other two indicators concern the mortgaged asset.
-/
namespace Talmud.MortgageCustomIndicators
open Catalog

def test (v w : Person) (r c b s : Prop) := v=«rav-pappa» ∧ w=«rav-huna-b-r-yehoshua» ∧ ((c ↔ ¬r) ∧ (b ↔ ¬r) ∧ (s ↔ r))

theorem criterion (r c b s : Prop) (h : test «rav-pappa» «rav-huna-b-r-yehoshua» r c b s) :
    (c ↔ b) ∧ (s ↔ ¬c) := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (r c b s : Prop) (h : test «rav-pappa» «rav-huna-b-r-yehoshua» r c b s) :
    test «rav-pappa» «rav-huna-b-r-yehoshua» (¬r) (¬c) (¬b) (¬s) ∧ ¬test «rav-pappa» «rav-huna-b-r-yehoshua» (¬r) c b s := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.MortgageCustomIndicators
