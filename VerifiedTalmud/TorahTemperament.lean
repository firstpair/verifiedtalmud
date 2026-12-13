import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 25b:7. Meir invokes Israel’s forcefulness in explaining the gift of Torah. A further reading says that without Torah no nation could withstand them.
MODEL: Test the counterfactual in the latter reading with Meir’s stated temperament as a premise. No claim that Torah guarantees resistance.
-/
namespace Talmud.TorahTemperament
open Catalog

def test (v : Person) (forceful granted resistance : Prop) := v=«rabbi-meir» ∧ (forceful ∧ ¬granted → ¬resistance)

theorem criterion (f g : Prop) :
    test «rabbi-meir» f g True ∧ ¬test «rabbi-meir» f False True ↔ f ∧ g := by
  simp [test] at * <;> grind

theorem boundary (f r : Prop) :
    test «rabbi-meir» f True r ∧ test «rabbi-meir» f False r ↔ ¬f ∨ ¬r := by
  simp [test] at * <;> grind

end Talmud.TorahTemperament
