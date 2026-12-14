import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 24b:7. Abaye counters Rabbi Zeira by separating retained status from liability for the incident.
MODEL: For the specific proposed counterexample, retained warning status is required but need not suffice for liability. Distinguish the additional condition securing liability.
-/
namespace Talmud.StatusLiabilityGap
open Catalog

def test (v w : Person) (r s l : Prop) := v=«rav-zera» ∧ w=«abaye» ∧ ((l ↔ r ∧ s))

theorem criterion (r s : Prop) :
    test «rav-zera» «abaye» r s False ∧ r ↔ r ∧ ¬s := by
  simp [test,«rav-zera»,«abaye»] at * <;> grind

theorem boundary (r s : Prop) :
    test «rav-zera» «abaye» r s r ↔ (r → s) := by
  simp [test,«rav-zera»,«abaye»] at * <;> grind

end Talmud.StatusLiabilityGap
