import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 41a:18-20. Rava explains Rav Hisda’s Paschal liability for hot-spring cooking as failure of the positive requirement.
MODEL: Let f indicate fire-derived heat, s Sabbath cooking liability, b violation of the boiling prohibition and p failure to roast. Test the no-fire objection by requiring f for either cooking liability. Interpret the Paschal report as b or p.
-/
namespace Talmud.HotSpringObligation
open Catalog

def test (v w : Person) (f s b p : Prop) := v=«rav-chisda» ∧ w=«rava» ∧ ((s → f) ∧ (b → f) ∧ (b ∨ p))

theorem criterion (s b p : Prop) :
    test «rav-chisda» «rava» False s b p ↔ ¬s ∧ ¬b ∧ p := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

theorem boundary (f s b : Prop) (q : test «rav-chisda» «rava» f s b False) :
    f ∧ b ∧ test «rav-chisda» «rava» f (¬s) b False := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

end Talmud.HotSpringObligation
