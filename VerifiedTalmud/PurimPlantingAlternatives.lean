import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 5b:11-12. Rabbi’s planting is explained by lack of a restrictive custom or by joyful planting within one.
MODEL: Restrict to the two proposed reconciliations after setting aside a general work prohibition.
-/
namespace Talmud.PurimPlantingAlternatives
open Catalog

def test (v : Person) (c j : Prop) := v=«rabi» ∧ (¬c ∨ c ∧ j)

theorem criterion (c j : Prop) :
    ¬test «rabi» c j ↔ c ∧ ¬j := by
  simp [test] at * <;> grind

theorem boundary (c j : Prop) :
    test «rabi» c j ∧ ¬test «rabi» c False ↔ c ∧ j := by
  simp [test] at * <;> grind

end Talmud.PurimPlantingAlternatives
