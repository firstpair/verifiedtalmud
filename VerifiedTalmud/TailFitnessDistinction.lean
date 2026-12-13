import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 84b:11. Rav Nahman bar Yitzhak distinguishes a valid offering from a portion fit for eating.
MODEL: For a valid offering let potential edibility include preparation by roasting but exclude an altar-designated portion. Test the broad and narrow criteria.
-/
namespace Talmud.TailFitnessDistinction
open Catalog

def test (v : Person) (r t u p : Prop) := v=«rav-nahman-b-yitzhak» ∧ (¬r ∨ ¬t ∧ (u ∨ p))

theorem criterion (t u p : Prop) :
    test «rav-nahman-b-yitzhak» False t u p ∧ ¬test «rav-nahman-b-yitzhak» True t u p ↔ t ∨ ¬u ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (r t u : Prop) :
    test «rav-nahman-b-yitzhak» r t u True ∧ ¬test «rav-nahman-b-yitzhak» r t u False ↔ r ∧ ¬t ∧ ¬u := by
  simp [test] at * <;> grind

end Talmud.TailFitnessDistinction
