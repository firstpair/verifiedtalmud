import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 72b:1. Rava requires intent toward the prohibited cutting. Abaye counts intent to cut even a detached plant.
MODEL: Model the accidental attached-plant result. Lifting and cutting are the two intended activities here.
-/
namespace Talmud.IntendedCut
open Catalog

def test (v : Person) (cut prohibitedTarget : Prop) := cut ∧ (v=«abaye» ∨ prohibitedTarget)

theorem gap (c p : Prop) :
    (test «abaye» c p ∧ ¬test «rava» c p) ↔ c ∧ ¬p := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem lifting (c : Prop) :
    (¬test «abaye» c False ∧ ¬test «rava» c False) ↔ ¬c := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.IntendedCut
