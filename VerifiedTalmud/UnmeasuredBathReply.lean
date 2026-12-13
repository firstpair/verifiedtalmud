import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 36a:5-6. Rava defends Rabbi Yose’s presumption of impurity against the bath’s supposed prior sufficiency.
MODEL: Test an unopposed presumption with prior impurity and a possible counterpresumption requiring a prior measurement showing sufficiency.
-/
namespace Talmud.UnmeasuredBathReply
open Catalog

def test (v w : Person) (i m s : Prop) := v=«rava» ∧ w=«rabbi-yose-b-chalafta» ∧ (i ∧ ¬(m ∧ s))

theorem criterion (i s : Prop) :
    test «rava» «rabbi-yose-b-chalafta» i False s ∧ ¬test «rava» «rabbi-yose-b-chalafta» i True s ↔ i ∧ s := by
  simp [test,«rava»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (i m : Prop) :
    (test «rava» «rabbi-yose-b-chalafta» i m True ↔ test «rava» «rabbi-yose-b-chalafta» i m False) ↔ (i → ¬m) := by
  simp [test,«rava»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.UnmeasuredBathReply
