import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 7b:13-16. The two reports about a displaced rung need not imply opposing classifications of ascent.
MODEL: Test three alternative distinctions between the reports, by legal question, prior deterioration, or firmness. In the last reading both are sound. Only contrast is modeled, not a direction of liability.
-/
namespace Talmud.LadderAlternativeReadings
open Catalog

def test (q a b f g : Prop) := q ∨ (a ↔ ¬b) ∨ ¬a ∧ ¬b ∧ (f ↔ ¬g)

theorem criterion (a b f g : Prop) :
    ¬test False a b f g ↔ (a ↔ b) ∧ (a ∨ (f ↔ g)) := by
  simp [test] at * <;> grind

theorem boundary (q f g : Prop) :
    test q False False f g ∧ ¬test q True True f g ↔ ¬q ∧ (f ↔ ¬g) := by
  simp [test] at * <;> grind

end Talmud.LadderAlternativeReadings
