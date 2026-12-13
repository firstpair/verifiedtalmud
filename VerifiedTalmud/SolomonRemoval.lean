import VerifiedTalmud.Catalog
/-! 30b:2. SOURCE the reply to Solomon, with two alternative supports. Only the two options in this exchange. -/
namespace Talmud.SolomonRemoval
open Catalog

def reply (asker : Person) (loaf child moved : Prop) :=
  asker = «king-solomon» ∧ (moved → loaf ∨ child)

theorem absence (l c : Prop) : ¬ reply «king-solomon» l c True ↔ ¬ l ∧ ¬ c := by
  simp [reply]

theorem minimal (l c : Prop) : reply «king-solomon» l c True ∧ ¬ (l ∧ c) ↔
    (l ∧ ¬ c) ∨ (c ∧ ¬ l) := by
  simp [reply]
  grind

theorem alternate : reply «king-solomon» True False True ∧ reply «king-solomon» False True True := by
  simp [reply]

end Talmud.SolomonRemoval
