import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 1:1:9. Jonah qualifies the contrast between a stand kept for seed and isolated stalks by actual gathering of greens.
MODEL: Test the proposed obligation where seed intent is disregarded. Do not infer an obligation on bare wood.
-/
namespace Talmud.GreensAndSeedIntent
open Catalog

def test (v : Person) (gathered isolated seedIntent : Prop) := v=«rabbi-yonah» ∧ gathered ∧ ¬(isolated ∧ seedIntent)

theorem criterion (g s : Prop) :
    test «rabbi-yonah» g False s ∧ ¬test «rabbi-yonah» g True s ↔ g ∧ s := by
  simp [test] at * <;> grind

theorem boundary (i s : Prop) :
    test «rabbi-yonah» True i s ∧ ¬test «rabbi-yonah» False i s ↔ ¬i ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.GreensAndSeedIntent
