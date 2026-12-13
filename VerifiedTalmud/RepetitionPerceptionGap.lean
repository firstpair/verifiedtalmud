import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 87a:7. Rav Huna reports Rav’s statement that repetition makes the wrong seem permitted.
MODEL: Isolate the effect attributed to repetition. Apparent permission p through this mechanism begins at two completed acts while actual permission a never follows. No conclusion about other causes of belief.
-/
namespace Talmud.RepetitionPerceptionGap
open Catalog

def test (v w : Person) (p a : Prop) (n : Nat) := v=«rav-huna» ∧ w=«rav» ∧ ((p ↔ 2≤n) ∧ ¬a)

theorem criterion (n : Nat) :
    test «rav-huna» «rav» True False (n+1) ∧ test «rav-huna» «rav» False False n ↔ n=1 := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (n m : Nat) (p a : Prop) (q : test «rav-huna» «rav» p a n) (h : p) :
    test «rav-huna» «rav» p a (n+m) ∧ ¬test «rav-huna» «rav» p True (n+m) := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.RepetitionPerceptionGap
