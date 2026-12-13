import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 41b:7. Rav Pappi and Rav Pappa transmit different rulings in Rava’s name about repayment.
MODEL: Fix a witnessed loan. Count only whether witnesses are required, apart from a later claim of absent witnesses.
-/
namespace Talmud.WitnessedLoanVersions
open Catalog

def test (v : Person) (e w : Prop) := v=«rav-pappi» ∧ w ∨ v=«rav-pappa» ∧ (e → w)

theorem criterion (e w : Prop) :
    test «rav-pappa» e w ∧ ¬test «rav-pappi» e w ↔ ¬e ∧ ¬w := by
  simp [test,«rav-pappi»,«rav-pappa»] at * <;> grind

theorem boundary (e w : Prop) :
    (test «rav-pappi» e w ↔ test «rav-pappa» e w) ↔ e ∨ w := by
  simp [test,«rav-pappi»,«rav-pappa»] at * <;> grind

end Talmud.WitnessedLoanVersions
