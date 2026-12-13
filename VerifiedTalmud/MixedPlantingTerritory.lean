import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 39a:8-10. Shmuel’s juxtaposition extends grafting beyond the Land while field language excludes foreign seed mixing.
MODEL: Evaluate scriptural geographic scope for grafting versus seeds only. Separate rabbinic restrictions are not decided.
-/
namespace Talmud.MixedPlantingTerritory
open Catalog

def test (v : Person) (g i : Prop) := v=«shmuel-(amora)» ∧ (g ∨ i)

theorem criterion (g i : Prop) :
    test «shmuel-(amora)» g i ∧ ¬test «shmuel-(amora)» g (¬i) ↔ i ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (g i : Prop) :
    test «shmuel-(amora)» g (¬i) ∧ test «shmuel-(amora)» (¬g) i ↔ (g ↔ i) := by
  simp [test] at * <;> grind

end Talmud.MixedPlantingTerritory
