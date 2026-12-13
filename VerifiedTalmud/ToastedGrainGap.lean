import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 11a:7-9. The objection to Rav Ashi’s processed-grain explanation considers Rava’s unusual harvesting reminder.
MODEL: For an operation ending with processing, test coverage both before and after. An ordinary harvest lacks the proposed early reminder.
-/
namespace Talmud.ToastedGrainGap
open Catalog

def test (v w : Person) (e p o : Prop) := v=«rav-ashi» ∧ w=«rava» ∧ ((e → ¬o) ∧ p)

theorem criterion (e p o : Prop) (h : test «rav-ashi» «rava» e p o) (q : e) :
    ¬o ∧ ¬test «rav-ashi» «rava» True p True := by
  simp [test,«rav-ashi»,«rava»] at * <;> grind

theorem boundary (e p : Prop) :
    test «rav-ashi» «rava» e p False ∧ ¬test «rav-ashi» «rava» e p True ↔ e ∧ p := by
  simp [test,«rav-ashi»,«rava»] at * <;> grind

end Talmud.ToastedGrainGap
