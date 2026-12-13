import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 87a:19. The laborer’s produce rule distinguishes attached produce during completion from detached produce before completion.
MODEL: Let g mean ground-grown, a attached and c the relevant completion stage, comparing only the two situations named and earlier work.
-/
namespace Talmud.HarvestStageEligibility
open Catalog

def test (g a c : Prop) := g ∧ (a ∧ c ∨ ¬a ∧ ¬c)

theorem criterion (g a c : Prop) :
    test g a c ∧ ¬test g (¬a) c ↔ g ∧ (a ↔ c) := by
  simp [test] at * <;> grind

theorem boundary (g a c : Prop) :
    (test g a c ↔ test g (¬a) (¬c)) ∧ ((test g a c ∨ test g a (¬c)) ↔ g) := by
  simp [test] at * <;> grind

end Talmud.HarvestStageEligibility
