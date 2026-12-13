import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 36a:9. Rav Sheshet’s reconciliation uses Rabban Gamliel’s credibility rule with a further premise of pleading on another’s behalf.
MODEL: Test whether an otherwise credible response is available, not the final court award.
-/
namespace Talmud.PleadingOnBehalf
open Catalog

def test (v w : Person) (c a p : Prop) := v=«rav-sheshet» ∧ w=«rabban-gamliel» ∧ c ∧ (a ∨ p)

theorem criterion (c a : Prop) :
    test «rav-sheshet» «rabban-gamliel» c a True ∧ ¬test «rav-sheshet» «rabban-gamliel» c a False ↔ c ∧ ¬a := by
  simp [test,«rav-sheshet»,«rabban-gamliel»] at * <;> grind

theorem boundary (c p : Prop) :
    test «rav-sheshet» «rabban-gamliel» c False p ↔ test «rav-sheshet» «rabban-gamliel» c True False ∧ p := by
  simp [test,«rav-sheshet»,«rabban-gamliel»] at * <;> grind

end Talmud.PleadingOnBehalf
