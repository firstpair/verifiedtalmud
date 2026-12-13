import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 106b:17-18. Rabbi requires salt and presentation, and Rava and Rav Pappa infer further requirements for offered wood.
MODEL: Test distinct requirements cumulatively, adding only the handful or only separate wood in the two derivations. Do not treat the further deductions as mutual denials.
-/
namespace Talmud.WoodOfferingDependencies
open Catalog

def test (v : Person) (s p h f : Prop) := s ∧ p ∧ (v=«rabi» ∨ v=«rava» ∧ h ∨ v=«rav-pappa» ∧ f)

theorem criterion (s p h f : Prop) :
    test «rava» s p h f ∧ test «rav-pappa» s p h f ↔ test «rabi» s p h f ∧ h ∧ f := by
  simp [test,«rabi»,«rava»,«rav-pappa»] at * <;> grind

theorem boundary (s p h f : Prop) (q : test «rabi» s p h f) :
    (test «rava» s p h f ↔ test «rav-pappa» s p h f) ↔ (h ↔ f) := by
  simp [test,«rabi»,«rava»,«rav-pappa»] at * <;> grind

end Talmud.WoodOfferingDependencies
