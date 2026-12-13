import VerifiedTalmud.Catalog

/-!
SOURCE: Meilah 4a:3-5. Rav Ashi allows later sprinkling to reveal whether the conflicting intentions occurred in one rite or two.
MODEL: Test when the two-rite dispute is reached. Distinguish evidence becoming operative from the historical grouping itself.
-/
namespace Talmud.RetrospectiveIntent
open Catalog

def test (v : Person) (completed separate : Prop) := v=«rav-ashi» ∧ completed ∧ separate

theorem transition (s : Prop) :
    (¬test «rav-ashi» False s ∧ test «rav-ashi» True s) ↔ s := by
  simp [test] at * <;> grind

theorem ambiguity (c s : Prop) :
    (¬test «rav-ashi» c s ∧ s) ↔ ¬c ∧ s := by
  simp [test] at * <;> grind

end Talmud.RetrospectiveIntent
