import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 88b:5-6. Rava objects to Rav Nahman bar Hisda’s sprouting restriction.
MODEL: Test the proposed necessary condition on each permitted substitute separately. Leave the factual growth properties of gold dust and ashes as independent premises.
-/
namespace Talmud.SproutingCounterexample
open Catalog

def test (v w : Person) (p g q a : Prop) := v=«rav-nahman-b-hisda» ∧ w=«rava» ∧ ((p → g) ∧ (q → a))

theorem criterion (g a : Prop) :
    test «rav-nahman-b-hisda» «rava» True g True a ↔ ¬(¬g ∨ ¬a) := by
  simp [test,«rav-nahman-b-hisda»,«rava»] at * <;> grind

theorem boundary (p g q a : Prop) (h : test «rav-nahman-b-hisda» «rava» p g q a) (s : p ∨ q) (z : ¬g) :
    q ∧ a ∧ ¬p := by
  simp [test,«rav-nahman-b-hisda»,«rava»] at * <;> grind

end Talmud.SproutingCounterexample
