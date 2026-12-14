import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 53a:12-13. Rav’s objection to designating meat for Passover is qualified by Rav Pappa’s contrast with reserving wheat.
MODEL: Keep custom about roast meat and the declaration distinct. The flag for roast use presupposes meat and the phrase is optional. Model just these two objections.
-/
namespace Talmud.PassoverDesignationScope
open Catalog

def test (v w : Person) (m r c d : Prop) := v=«rav» ∧ w=«rav-pappa» ∧ ((r → m ∧ c) ∧ ¬(m ∧ d))

theorem criterion (m r c : Prop) :
    test «rav» «rav-pappa» m r c True ↔ ¬m ∧ ¬r := by
  simp [test,«rav»,«rav-pappa»] at * <;> grind

theorem boundary (m c d : Prop) :
    test «rav» «rav-pappa» m True c d ∧ ¬test «rav» «rav-pappa» m True c (¬d) ↔ m ∧ c ∧ ¬d := by
  simp [test,«rav»,«rav-pappa»] at * <;> grind

end Talmud.PassoverDesignationScope
