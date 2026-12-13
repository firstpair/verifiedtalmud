import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:1:11. Rabbi Yohanan’s penalty reading and Rav’s decree reading differ for a condition arising through another person or spontaneously.
MODEL: In this part of the heave discussion a marks action by another and s spontaneous origin. Hold the condition fixed and otherwise assume personal agency.
-/
namespace Talmud.HeaveFineOrDecree
open Catalog

def test (v : Person) (a s : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ ¬a ∧ ¬s) ∨ v=«rav»

theorem criterion (a s : Prop) :
    test «rav» a s ∧ ¬test «rabbi-yochanan-b-napacha» a s ↔ a ∨ s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (s : Prop) :
    (test «rabbi-yochanan-b-napacha» False s ↔ test «rabbi-yochanan-b-napacha» True s) ↔ s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

end Talmud.HeaveFineOrDecree
