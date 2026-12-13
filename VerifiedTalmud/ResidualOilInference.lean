import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:1:19. Gamliel the Twin asks about adding ordinary oil and the reply identifies only a waiver of extraction.
MODEL: Separate an obligation to extract from permission to add and permission to light. The report constrains only the first. Test the proposed practice as requiring both permissions.
-/
namespace Talmud.ResidualOilInference
open Catalog

def test (v : Person) (o d e : Prop) := v=«gamliel-the-twin» ∧ (¬o ∧ d ∧ e)

theorem criterion (o d e : Prop) :
    test «gamliel-the-twin» o True True ∧ ¬test «gamliel-the-twin» o d e ↔ ¬o ∧ (¬d ∨ ¬e) := by
  simp [test] at * <;> grind

theorem boundary (o d e : Prop) (h : ¬test «gamliel-the-twin» o d e) :
    test «gamliel-the-twin» o True e ↔ ¬o ∧ ¬d ∧ e := by
  simp [test] at * <;> grind

end Talmud.ResidualOilInference
