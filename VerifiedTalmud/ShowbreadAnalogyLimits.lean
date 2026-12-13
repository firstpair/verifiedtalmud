import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 37a:1-3. Huna compares a handbreadth of showbread. Yosef challenges transfer across different workers, kneading and oven conditions.
MODEL: Test support for that analogy holding thickness fixed. Group fuel, oven heat and construction under matching conditions. Do not infer a final permission.
-/
namespace Talmud.ShowbreadAnalogyLimits
open Catalog

def test (v : Person) (thickness diligence kneading conditions : Prop) := thickness ∧ (v=«rav-huna» ∨ v=«rav-yosef-b-chiyya» ∧ diligence ∧ kneading ∧ conditions)

theorem criterion (t d k c : Prop) :
    test «rav-huna» t d k c ∧ ¬test «rav-yosef-b-chiyya» t d k c ↔ t ∧ (¬d ∨ ¬k ∨ ¬c) := by
  simp [test,«rav-huna»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (t d k : Prop) :
    test «rav-yosef-b-chiyya» t d k True ∧ ¬test «rav-yosef-b-chiyya» t d k False ↔ t ∧ d ∧ k := by
  simp [test,«rav-huna»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.ShowbreadAnalogyLimits
