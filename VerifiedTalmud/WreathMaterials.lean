import VerifiedTalmud.Catalog
/-! 49b:4. The first two positions on wedding wreaths. The third, stricter position is outside this comparison. -/
namespace Talmud.WreathMaterials
open Catalog

inductive Material where
  | mineral
  | floral
  | reed
  deriving DecidableEq

def ban (p : Person) (m : Material) := m = .mineral ∨ (p = «shmuel-(amora)» ∧ m = .floral)

theorem extension (m : Material) : ban «rav» m → ban «shmuel-(amora)» m := by
  have n : «rav» ≠ «shmuel-(amora)» := by decide
  simp [ban,n]
  grind

theorem boundary (m : Material) : ban «shmuel-(amora)» m ∧ ¬ ban «rav» m ↔ m = .floral := by
  have n : «rav» ≠ «shmuel-(amora)» := by decide
  cases m <;> simp [ban,n]

end Talmud.WreathMaterials
