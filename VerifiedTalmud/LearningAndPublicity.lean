import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 18a:1-3. The challenge from Abba Shaul receives a distinction between learning and doing, followed by a separate publicity objection.
MODEL: Model how the discussion answers the charge, not a personal ruling by Abba Shaul on publicity. Only educational purpose defeats the initial objection and publicity supplies an independent ground.
-/
namespace Talmud.LearningAndPublicity
open Catalog

def test (v : Person) (l p : Prop) := v=«abba-shaul» ∧ (¬l ∨ p)

theorem criterion (l p : Prop) :
    test «abba-shaul» l p ∧ ¬test «abba-shaul» l False ↔ l ∧ p := by
  simp [test] at * <;> grind

theorem boundary (l p : Prop) :
    (test «abba-shaul» l p ∧ test «abba-shaul» (¬l) p) ↔ p := by
  simp [test] at * <;> grind

end Talmud.LearningAndPublicity
