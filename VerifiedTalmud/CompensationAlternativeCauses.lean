import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 46b:6-7. Rav Yehuda transmits Shmuel’s no-oath case and the discussion excludes alternative causes.
MODEL: Fix the entry and exit evidence. Model direct self-causation, accident and a third party as distinct alternatives to be ruled out to use this route.
-/
namespace Talmud.CompensationAlternativeCauses
open Catalog

def test (v w : Person) (s a t : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (¬s ∧ ¬a ∧ ¬t)

theorem criterion (s a t : Prop) :
    ¬s ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» s a t ↔ ¬s ∧ (a ∨ t) := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s a t : Prop) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» False a t ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» s a t ↔ s ∧ ¬a ∧ ¬t := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.CompensationAlternativeCauses
