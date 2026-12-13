import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 14b:14-15. Rabbi Elazar prefers the southern side as preserving both texts. Rav Ashi explains the alignment by the altar’s position.
MODEL: Represent Rav Ashi’s geometry by an alignment flag. Require joint satisfaction, with the west-only placement failing the southern text.
-/
namespace Talmud.CornerReconciliation
open Catalog

def test (v : Person) (interpreter : Person) (south aligned : Prop) := v=«rabbi-elazar-b-shamua» ∧ interpreter=«rav-ashi» ∧ south ∧ (¬south ∨ aligned)

theorem residual (s a : Prop) :
    (s ∧ ¬test «rabbi-elazar-b-shamua» «rav-ashi» s a) ↔ s ∧ ¬a := by
  simp [test,«rabbi-elazar-b-shamua»,«rav-ashi»] at * <;> grind

theorem uniqueness (s t a : Prop) (h : test «rabbi-elazar-b-shamua» «rav-ashi» s a) :
    test «rabbi-elazar-b-shamua» «rav-ashi» t a ↔ (t ↔ s) := by
  simp [test,«rabbi-elazar-b-shamua»,«rav-ashi»] at * <;> grind

end Talmud.CornerReconciliation
