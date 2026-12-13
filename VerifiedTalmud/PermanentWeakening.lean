import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 96b:10-13. Rav Pappa includes irreversible weakening within the aging rule for an animal.
MODEL: Test this ground of payment at the original value only. Separate literal aging from weakening and its reversibility. No decision about another ground of recovery.
-/
namespace Talmud.PermanentWeakening
open Catalog

def test (v : Person) (a w r : Prop) := v=«rav-pappa» ∧ (a ∨ w ∧ ¬r)

theorem criterion (a w r : Prop) :
    test «rav-pappa» a w r ∧ ¬test «rav-pappa» a False r ↔ ¬a ∧ w ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (a w : Prop) :
    (test «rav-pappa» a w True ↔ test «rav-pappa» a w False) ↔ (w → a) := by
  simp [test] at * <;> grind

end Talmud.PermanentWeakening
