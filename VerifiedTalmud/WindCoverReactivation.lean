import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 87a:12-13. Rabbi Yohanan distinguishes reexposure and Rav Pappa infers no permanent rejection of a commandment.
MODEL: After wind coverage let u mean uncovered again, r a discernible trace and b a renewed obligation. Let d test a rival permanent-disqualification hypothesis. Require discernible exposure for the comparison with absorption.
-/
namespace Talmud.WindCoverReactivation
open Catalog

def test (v w : Person) (u r b d : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rav-pappa» ∧ ((b ↔ u ∧ r) ∧ (d → ¬b))

theorem criterion (u r d : Prop) :
    test «rabbi-yochanan-b-napacha» «rav-pappa» u r True d ↔ u ∧ r ∧ ¬d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-pappa»] at * <;> grind

theorem boundary (u r b : Prop) :
    test «rabbi-yochanan-b-napacha» «rav-pappa» u r b True ∧ test «rabbi-yochanan-b-napacha» «rav-pappa» u r b False ↔ ¬b ∧ (¬u ∨ ¬r) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-pappa»] at * <;> grind

end Talmud.WindCoverReactivation
