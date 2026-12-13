import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 5b:2-4. Rava needs the special verse for effectiveness while Abaye needs it to preserve the original sanctity.
MODEL: Compare counterfactual defaults in the absence of the clause. Track holiness of original and substitute independently. No permission is inferred.
-/
namespace Talmud.SubstitutionTextRoles
open Catalog

def test (v : Person) (t o s : Prop) := v=«rava» ∧ o ∧ (s ↔ t) ∨ v=«abaye» ∧ s ∧ (o ↔ t)

theorem criterion (t o s : Prop) :
    test «rava» t o s ∧ test «abaye» t o s ↔ t ∧ o ∧ s := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (o s : Prop) (h : test «rava» False o s ∨ test «abaye» False o s) :
    (o ↔ ¬s) ∧ (o ↔ test «rava» False o s) := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.SubstitutionTextRoles
