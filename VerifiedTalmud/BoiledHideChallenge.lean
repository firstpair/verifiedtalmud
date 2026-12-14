import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 28b:14-15. Rava challenges Abaye’s proposed palm distinction using food status after boiling hide.
MODEL: Model whether the counterexample transfers by analogy, distinguishing a universal denial of cooking efficacy from a local palm distinction.
-/
namespace Talmud.BoiledHideChallenge
open Catalog

def test (v w : Person) (a h p : Prop) := v=«abaye» ∧ w=«rava» ∧ ((a ∧ h → p))

theorem criterion (a h : Prop) :
    test «abaye» «rava» a h True ∧ ¬test «abaye» «rava» a h False ↔ a ∧ h := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (h p : Prop) (q : test «abaye» «rava» True h p) :
    ¬p → ¬h ∧ ¬test «abaye» «rava» True True p := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.BoiledHideChallenge
