import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 18b:2-3. Rav Huna son of Rav Natan challenges two statements of Abaye and the answer distinguishes their scope.
MODEL: Model the contextual implications used in the challenge. Excuse e implies distance from the expected date in the first case and double liability d implies proximity in the second. No sufficiency claims.
-/
namespace Talmud.AbayeCaseSeparation
open Catalog

def test (v w : Person) (e d a b : Prop) := v=«rav-huna-b-rav-natan» ∧ w=«abaye» ∧ ((e → ¬a) ∧ (d → b))

theorem criterion (e d a b : Prop) (h : test «rav-huna-b-rav-natan» «abaye» e d a b) (q : a ↔ b) :
    ¬(e ∧ d) := by
  simp [test,«rav-huna-b-rav-natan»,«abaye»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rav-huna-b-rav-natan» «abaye» True True a b ↔ ¬a ∧ b := by
  simp [test,«rav-huna-b-rav-natan»,«abaye»] at * <;> grind

end Talmud.AbayeCaseSeparation
