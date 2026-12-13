import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 2b:10-13. Two proposed limits on oath-free division under Sumakhos focus on uncertainty or a preexisting financial nexus.
MODEL: Compare the suggested explanations independently. Restrict to two equally certain or equally uncertain claims.
-/
namespace Talmud.SumakhosAlternatives
open Catalog

def test (v : Person) (certaintyReading uncertain nexus : Prop) := v=«sumkhos» ∧ ((certaintyReading ∧ uncertain) ∨ (¬certaintyReading ∧ nexus))

theorem distinguish (u n : Prop) :
    ¬(test «sumkhos» True u n ↔ test «sumkhos» False u n) ↔ ¬(u ↔ n) := by
  simp [test] at * <;> grind

theorem robust (u n : Prop) :
    (test «sumkhos» True u n ∧ test «sumkhos» False u n) ↔ u ∧ n := by
  simp [test] at * <;> grind

end Talmud.SumakhosAlternatives
