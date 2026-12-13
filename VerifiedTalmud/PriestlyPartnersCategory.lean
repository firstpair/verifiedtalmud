import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 50a:13-15. Rava answers that a partners’ offering shares the relevant treatment with a public offering. The court-error bull nevertheless distinguishes the categories.
MODEL: Compare the proposed legal explanations for the priestly group. Test exemption from the disputed disposal and inclusion in the court-error rule separately.
-/
namespace Talmud.PriestlyPartnersCategory
open Catalog

def test (v : Person) (publicGroup partners courtError : Prop) := v=«rava» ∧ (publicGroup ∨ partners ∧ ¬courtError)

theorem criterion (g p : Prop) :
    test «rava» g p False ∧ ¬test «rava» g p True ↔ ¬g ∧ p := by
  simp [test] at * <;> grind

theorem boundary (g p : Prop) :
    (∀ c : Prop, test «rava» g p c) ↔ g := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h c
    simp [test,h]

end Talmud.PriestlyPartnersCategory
