import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:6:7. Rabbi Elazar transmits the argument selecting a use allowed for the living but denied for the dead.
MODEL: Compare only the proposed alternatives. Eligibility for the living is indispensable before the contrast can operate.
-/
namespace Talmud.AnointingElimination
open Catalog

def test (v : Person) (l d : Prop) := v=«rabbi-elazar-b-pedat» ∧ (l ∧ ¬d)

theorem criterion (l d : Prop) :
    ¬test «rabbi-elazar-b-pedat» l d ∧ ¬test «rabbi-elazar-b-pedat» d l ↔ (l ↔ d) := by
  simp [test] at * <;> grind

theorem boundary (l d : Prop) :
    test «rabbi-elazar-b-pedat» l False ∧ ¬test «rabbi-elazar-b-pedat» l d ↔ l ∧ d := by
  simp [test] at * <;> grind

end Talmud.AnointingElimination
