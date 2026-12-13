import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 47a:1-2. Rav Yosef supports Rabbi Yohanan’s no-blessing ruling with the visiting sages and rules out reliance on an earlier blessing.
MODEL: Assume the only alternative excuse for omission was the once-per-festival view together with a prior blessing. Represent consistency with the observed omission, using the fields tradition as absence of a prior blessing.
-/
namespace Talmud.FirstVisitEvidence
open Catalog

def test (v w : Person) (n p o : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabbi-yochanan-b-napacha» ∧ (n ∨ p ∧ o)

theorem criterion (n p : Prop) :
    (test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n p True ∧ ¬test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n p False) ↔ ¬n ∧ p := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (n o : Prop) :
    test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n False o ↔ (test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n True o ∧ test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n True (¬o)) := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FirstVisitEvidence
