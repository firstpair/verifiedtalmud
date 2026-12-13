import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 75b:1-2. Akiva bars both courtyards after one omission. The Sages preserve the inner courtyard in one placement case.
MODEL: Fix exactly one omitted contribution. Track which courtyard can still be used.
-/
namespace Talmud.InnerCourtyardIndependence
open Catalog

def test (v : Person) (sages innerDeposit innerOmission innerUse : Prop) := v=«rabbi-akiva» ∧ sages ∧ innerDeposit ∧ ¬innerOmission ∧ innerUse

theorem criterion (d o : Prop) :
    test «rabbi-akiva» True d o True ∧ ¬test «rabbi-akiva» False d o True ↔ d ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (s d o : Prop) :
    (∃ u : Prop, test «rabbi-akiva» s d o u) ↔ s ∧ d ∧ ¬o := by
  constructor
  · rintro ⟨u,h⟩
    simp [test] at h <;> grind
  · intro h
    exact ⟨True,by simp [test] at * <;> grind⟩

end Talmud.InnerCourtyardIndependence
