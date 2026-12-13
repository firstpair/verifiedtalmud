import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 51b:2. Shmuel distinguishes the certain displacement in Rabbi Meir’s case from a sale where displacement is uncertain.
MODEL: Use two possible outcomes and require both to eliminate the right for the objection based on certainty. Contrast that objection with a possible-displacement test only.
-/
namespace Talmud.ShmuelCertainDisplacement
open Catalog

def test (v w : Person) (u a b : Prop) := v=«shmuel-(amora)» ∧ w=«rabbi-meir» ∧ ((u ∧ a ∧ b) ∨ (¬u ∧ (a ∨ b)))

theorem criterion (a b : Prop) :
    test «shmuel-(amora)» «rabbi-meir» False a b ∧ ¬test «shmuel-(amora)» «rabbi-meir» True a b ↔ ¬(a ↔ b) := by
  simp [test,«shmuel-(amora)»,«rabbi-meir»] at * <;> grind

theorem boundary (b : Prop) :
    (test «shmuel-(amora)» «rabbi-meir» True True b ∧ ¬test «shmuel-(amora)» «rabbi-meir» True False b ↔ b) ∧ (test «shmuel-(amora)» «rabbi-meir» False True b ∧ ¬test «shmuel-(amora)» «rabbi-meir» False False b ↔ ¬b) := by
  simp [test,«shmuel-(amora)»,«rabbi-meir»] at * <;> grind

end Talmud.ShmuelCertainDisplacement
