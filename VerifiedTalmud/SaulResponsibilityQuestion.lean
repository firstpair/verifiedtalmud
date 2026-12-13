import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 22b:8-9. Saul contrasts the responsibility of adults with that of children and of humans with that of animals.
MODEL: Test the two proposed transfers of culpability against his questions. Do not assert any group’s guilt. The adult case counts as a human case.
-/
namespace Talmud.SaulResponsibilityQuestion
open Catalog

def test (v : Person) (a h c k : Prop) := v=«king-saul» ∧ ((a → h) ∧ ((a ∧ ¬c) ∨ (h ∧ ¬k)))

theorem criterion (a h c k : Prop) (h₁ : a) :
    test «king-saul» a h c k ↔ h ∧ ¬(c ∧ k) := by
  simp [test] at * <;> grind

theorem boundary (a h c k : Prop) (q : test «king-saul» a h c k) :
    h ∧ (k → a ∧ ¬c) := by
  simp [test] at * <;> grind

end Talmud.SaulResponsibilityQuestion
