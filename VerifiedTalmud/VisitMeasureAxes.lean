import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 39b:15. Abaye challenges a reward-only reading and removes a rank restriction, while Rava includes even a hundred visits in a day.
MODEL: Contrast a proposed rank ceiling with a finite frequency cap. A cap consistent with the hundred example need not imply unlimited visits. No medical recommendation.
-/
namespace Talmud.VisitMeasureAxes
open Catalog

def test (v : Person) (r : Prop) (n : Nat) := v=«abaye» ∧ ¬r ∨ v=«rava» ∧ 100≤n

theorem criterion (r : Prop) (n : Nat) :
    test «abaye» r n ∧ ¬test «rava» r n ↔ ¬r ∧ n<100 := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (n m : Nat) (q : test «rava» False n) :
    test «abaye» False (n+m) ∧ test «rava» False (n+m) ∧ n<n+m+1 := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.VisitMeasureAxes
