import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 11b:12-14. Rava distinguishes consecrating the whole for value from the limb question, which may require two successive inferences.
MODEL: Count the change of status and the extension to the whole as independent steps. Vary whether two steps may be combined.
-/
namespace Talmud.ConsecrationTwoSteps
open Catalog

def test (v : Person) (double valueOnly partOnly : Prop) := v=«rava» ∧ (double ∨ ¬valueOnly ∨ ¬partOnly)

theorem criterion (v p : Prop) :
    test «rava» True v p ∧ ¬test «rava» False v p ↔ v ∧ p := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) :
    (∀ p : Prop, test «rava» d True p) ↔ d := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h p
    simp [test,h]

end Talmud.ConsecrationTwoSteps
