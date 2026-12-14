import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 9:6:5. Rabbi Yaakov bar Aha praises an episode combining an averted gaze and a public directive.
MODEL: Test whether avoiding further observation precludes local rebuke. Treat a delivered correction as sufficient evidence of rebuke regardless of gaze.
-/
namespace Talmud.MarketReproofDistinction
open Catalog

def test (v : Person) (g d r : Prop) := v=«rabbi-yaakov-b-acha» ∧ ((d → r) ∧ (g → ¬r))

theorem criterion (g d : Prop) :
    ¬test «rabbi-yaakov-b-acha» g d True ∧ ¬test «rabbi-yaakov-b-acha» g d False ↔ g ∧ d := by
  simp [test] at * <;> grind

theorem boundary (d r : Prop) (q : test «rabbi-yaakov-b-acha» False d r) :
    ¬test «rabbi-yaakov-b-acha» True d r ↔ r := by
  simp [test] at * <;> grind

end Talmud.MarketReproofDistinction
