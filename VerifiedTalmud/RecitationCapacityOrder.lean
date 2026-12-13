import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:6:4. Samuel bar Isaac distinguishes capacity from actual recitation. Mana adds an order requirement if recitation is undertaken.
MODEL: Track compliance with both instructions without declaring every procedural fault invalidating.
-/
namespace Talmud.RecitationCapacityOrder
open Catalog

def test (v : Person) (capable recites ordered : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ capable ∧ (recites → ordered)

theorem criterion (c o : Prop) :
    test «rabbi-shmuel-b-yitzhak» c False o ∧ ¬test «rabbi-shmuel-b-yitzhak» c True o ↔ c ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (r o : Prop) :
    ¬test «rabbi-shmuel-b-yitzhak» False r o ∧ test «rabbi-shmuel-b-yitzhak» True r o ↔ ¬r ∨ o := by
  simp [test] at * <;> grind

end Talmud.RecitationCapacityOrder
