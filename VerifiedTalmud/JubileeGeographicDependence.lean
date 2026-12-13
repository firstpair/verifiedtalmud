import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 38b:5-6. The release rule is read as synchronizing jurisdictions rather than limiting liberty to the Land.
MODEL: Use domestic and outside applicability and compare the synchronized reading with outside exclusion in every period.
-/
namespace Talmud.JubileeGeographicDependence
open Catalog

def test (s d o : Prop) := (s ∧ (d ↔ o)) ∨ (¬s ∧ ¬o)

theorem criterion (d z : Prop) :
    test True d z ∧ test False d z ↔ ¬d ∧ ¬z := by
  simp [test] at * <;> grind

theorem boundary (d x o : Prop) (h : test True d o) (q : test True x (¬o)) :
    (d ↔ ¬x) ∧ ¬(test False d o ∧ test False x (¬o)) := by
  simp [test] at * <;> grind

end Talmud.JubileeGeographicDependence
