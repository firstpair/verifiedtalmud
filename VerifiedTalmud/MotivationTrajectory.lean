import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 22b:5. Abaye and Rava oppose listing reward and fear motives as disqualifying because practice can lead to sincerity.
MODEL: Let x and y record admitted motives of reward and fear. Let p be permission to continue, s an eventual sincere practice reached by continuing, and b a proposed blanket exclusion of either motive. Only necessity of continuing along this route is assumed, not certainty of improvement.
-/
namespace Talmud.MotivationTrajectory
open Catalog

def test (v w : Person) (x y p s b : Prop) := v=«abaye» ∧ w=«rava» ∧ ((s → p) ∧ (b ∧ (x ∨ y) → ¬p))

theorem criterion (x y p s b : Prop) (h : test «abaye» «rava» x y p s b) (k : x ∨ y) (l : s) :
    p ∧ ¬b ∧ test «abaye» «rava» y x p s b := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (x y b : Prop) :
    test «abaye» «rava» x y True True b ∧ test «abaye» «rava» x y True False b ↔ ¬b ∨ ¬(x ∨ y) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.MotivationTrajectory
