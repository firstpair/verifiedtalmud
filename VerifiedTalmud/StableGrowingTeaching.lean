import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 3b:2-4. The goad, nails and planting images correct possible overextensions of one another.
MODEL: Separate stable direction and growth from the rejected inferences of instability and diminution. Do not infer a single ruling from common origin.
-/
namespace Talmud.StableGrowingTeaching
open Catalog

def test (g s f : Prop) := g ∧ s ∧ f

theorem criterion (g s f : Prop) (q : test g s f) :
    ¬(g → ¬s) ∧ ¬(s → ¬f) := by
  simp [test] at * <;> grind

theorem boundary (g s f : Prop) :
    test g s f ↔ (g ∧ s) ∧ (s ∧ f) := by
  simp [test] at * <;> grind

end Talmud.StableGrowingTeaching
