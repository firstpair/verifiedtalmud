import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 33b:3. Rabbi Elazar associates failure to stand with wickedness, short life and forgotten learning.
MODEL: Model the homily as one-way implications, without predicting outcomes.
-/
namespace Talmud.FailureToStand
open Catalog

def test (v : Person) (stood wicked long retained : Prop) := v=«rabbi-elazar-b-pedat» ∧ (¬stood → wicked ∧ ¬long ∧ ¬retained)

theorem criterion (w l r : Prop) :
    ¬test «rabbi-elazar-b-pedat» False w l r ↔ ¬w ∨ l ∨ r := by
  simp [test] at * <;> grind

theorem boundary (w l r : Prop) :
    test «rabbi-elazar-b-pedat» True w l r ∧ test «rabbi-elazar-b-pedat» False w l r ↔ w ∧ ¬l ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.FailureToStand
