import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 116a:13-16. Abel’s offering is read as fatty portions or as choice animals. Only the first supports the proposed inference to a partial offering.
MODEL: Take the two proposed readings as exclusive explanations and test what can be inferred about the offering without a separate premise fixing the reading.
-/
namespace Talmud.AbelOfferingInference
open Catalog

def test (v : Person) (portion choice partialOffer : Prop) := v=«abel» ∧ (portion ↔ ¬choice) ∧ (portion → partialOffer)

theorem criterion (p c : Prop) :
    test «abel» p c False ↔ ¬p ∧ c := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) :
    test «abel» False c True ∧ test «abel» False c False ↔ c := by
  simp [test] at * <;> grind

end Talmud.AbelOfferingInference
