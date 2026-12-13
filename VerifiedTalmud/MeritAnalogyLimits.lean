import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4b:14-17. Rav invokes merit like Abraham’s and the next interpretation invokes receiving Torah like Moses.
MODEL: Treat the two examples as proposed exemptions each denied under the stated transgression. No transgression is ascribed to the figures used for comparison. Compare a hypothetical combined-merit exception.
-/
namespace Talmud.MeritAnalogyLimits
open Catalog

def test (v w : Person) (a b x : Prop) := v=«rav» ∧ w=«abraham» ∧ ((a → ¬x) ∧ (b → ¬x))

theorem criterion (a b x : Prop) (h : test «rav» «abraham» a b x) (q : x) :
    ¬a ∧ ¬b := by
  simp [test,«rav»,«abraham»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rav» «abraham» a b False ∧ ¬test «rav» «abraham» a b (a ∧ b) ↔ a ∧ b := by
  simp [test,«rav»,«abraham»] at * <;> grind

end Talmud.MeritAnalogyLimits
