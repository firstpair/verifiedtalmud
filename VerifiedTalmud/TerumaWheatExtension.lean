import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 33b:8. Rav Huna’s bread limitation contrasts with Rabbi Yohanan’s extension to wheat.
MODEL: Compare the stated food categories only, before the further qualification prompted by the objection. Include oil as common ground. No inference about untreated grain in practice.
-/
namespace Talmud.TerumaWheatExtension
open Catalog

def test (v : Person) (b o w : Prop) := (b ∨ o) ∧ (v=«rav-huna» ∨ v=«rabbi-yochanan-b-napacha») ∨ v=«rabbi-yochanan-b-napacha» ∧ w

theorem criterion (b o w : Prop) :
    test «rabbi-yochanan-b-napacha» b o w ∧ ¬test «rav-huna» b o w ↔ w ∧ ¬b ∧ ¬o := by
  simp [test,«rav-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (b o w : Prop) :
    (test «rav-huna» b o w ↔ test «rabbi-yochanan-b-napacha» b o w) ↔ (w → b ∨ o) := by
  simp [test,«rav-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TerumaWheatExtension
