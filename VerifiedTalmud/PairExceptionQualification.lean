import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 151b:10. Rav Pappa’s assertion about a pair faces reported counterexamples explained by Rami bar Abba.
MODEL: Represent the reconciliation as a restriction to perceived human status, without making a factual claim about animal behavior. Test the apparent exception rather than predicting any event.
-/
namespace Talmud.PairExceptionQualification
open Catalog

def test (v w : Person) (p h e : Prop) := v=«rav-pappa» ∧ w=«rami-b-abba» ∧ ((p ∧ h → ¬e))

theorem criterion (p h e : Prop) (m : test «rav-pappa» «rami-b-abba» p h e) :
    (p ∧ e → ¬h) ∧ (h ∧ e → ¬p) := by
  simp [test,«rav-pappa»,«rami-b-abba»] at * <;> grind

theorem boundary (p h : Prop) :
    test «rav-pappa» «rami-b-abba» p h True ∧ ¬test «rav-pappa» «rami-b-abba» p True True ↔ p ∧ ¬h := by
  simp [test,«rav-pappa»,«rami-b-abba»] at * <;> grind

end Talmud.PairExceptionQualification
