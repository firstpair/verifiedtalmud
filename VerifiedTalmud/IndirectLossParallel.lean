import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 119a:13-17. The discussion defends Rabbi Yohanan’s analogy successively against restrictions to personal, uncompensated and direct loss.
MODEL: Track whether three proposed exclusions remain after separate replies. Consider only the scope of this rhetoric, not damages assessment.
-/
namespace Talmud.IndirectLossParallel
open Catalog

def test (v : Person) (p c d : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬p ∧ ¬c ∧ ¬d)

theorem criterion (p c d : Prop) :
    test «rabbi-yochanan-b-napacha» p False d ∧ ¬test «rabbi-yochanan-b-napacha» p c d ↔ ¬p ∧ c ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (p c d : Prop) :
    test «rabbi-yochanan-b-napacha» False c d ∧ test «rabbi-yochanan-b-napacha» p c False ↔ test «rabbi-yochanan-b-napacha» p c d := by
  simp [test] at * <;> grind

end Talmud.IndirectLossParallel
