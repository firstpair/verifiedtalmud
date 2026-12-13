import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 42b:18. Rabbi Meir’s future palm fruit precedent is challenged by uncertainty of both event and payment.
MODEL: Model a narrow predictability analogy requiring confidence in both stages. No decision about transferability.
-/
namespace Talmud.PalmAndFutureClaim
open Catalog

def test (v : Person) (e p : Prop) := v=«rabbi-meir» ∧ (e ∧ p)

theorem criterion (e p : Prop) :
    ¬test «rabbi-meir» e p ↔ ¬e ∨ (e ∧ ¬p) := by
  simp [test] at * <;> grind

theorem boundary (e p : Prop) :
    (test «rabbi-meir» e p ↔ e) ↔ (e → p) := by
  simp [test] at * <;> grind

end Talmud.PalmAndFutureClaim
