import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 17a:6. Rav Pappa assimilates natron to metal and Rabbi Yohanan reports the joint classification.
MODEL: Compare the textual vessel condition for diluted drinks kept overnight with a metal-only test. This is historical classification only, not a health claim.
-/
namespace Talmud.NatronClassExtension
open Catalog

def test (v w : Person) (o m n : Prop) := v=«rav-pappa» ∧ w=«rabbi-yochanan-b-napacha» ∧ (o ∧ (m ∨ n))

theorem criterion (o m n : Prop) :
    test «rav-pappa» «rabbi-yochanan-b-napacha» o m n ∧ ¬test «rav-pappa» «rabbi-yochanan-b-napacha» o m False ↔ o ∧ n ∧ ¬m := by
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (o m n : Prop) :
    (test «rav-pappa» «rabbi-yochanan-b-napacha» o m n ↔ test «rav-pappa» «rabbi-yochanan-b-napacha» (¬o) m n) ↔ ¬m ∧ ¬n := by
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.NatronClassExtension
