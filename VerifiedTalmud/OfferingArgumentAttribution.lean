import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 67b:2-4. Rava’s proof and its rebuttal prompt a choice between retraction and divided attribution with Rav Pappa.
MODEL: Allow either report to be reassigned, since the passage does not specify which. Restrict retraction to the reading where both reports were Rava’s.
-/
namespace Talmud.OfferingArgumentAttribution
open Catalog

def test (p q : Person) (r : Prop) := (p=«rava» ∧ q=«rava» ∧ r) ∨ (¬r ∧ ((p=«rav-pappa» ∧ q=«rava») ∨ (p=«rava» ∧ q=«rav-pappa»)))

theorem criterion (p q : Person) (r : Prop) (h : test p q r) :
    (p=q ↔ r) ∧ (p≠«rava» → q=«rava») := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

theorem boundary (p q : Person) (h : test p q False) :
    test q p False ∧ ¬test p p False ∧ ¬test q q False := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

end Talmud.OfferingArgumentAttribution
