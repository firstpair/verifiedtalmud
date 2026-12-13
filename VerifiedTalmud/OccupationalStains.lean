import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 98b:3-4. Rava leaves unresolved whether the dual tradesman minds the two stains together.
MODEL: Distinguish the two single-trade objections from an additional combined-stain objection. Fix both stains present.
-/
namespace Talmud.OccupationalStains
open Catalog

def test (v : Person) (butcher seller minds : Prop) := v=«rava» ∧ (¬butcher ∨ ¬seller ∨ minds)

theorem openCase (b s : Prop) :
    ¬(test «rava» b s True ↔ test «rava» b s False) ↔ b ∧ s := by
  simp [test] at * <;> grind

theorem certain (b s : Prop) :
    (test «rava» b s True ∧ test «rava» b s False) ↔ ¬b ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.OccupationalStains
