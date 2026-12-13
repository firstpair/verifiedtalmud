import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 30b:11. Abaye asks whether the special immersion implies a general obligation and Rav Yosef distinguishes habitual exposure.
MODEL: Compare a universal requirement for entry with a special one for the cited class. Let s denote the special class, g the universal reading and i a requirement. Do not decide the source of any actual immersion.
-/
namespace Talmud.ImmersionSpecialCase
open Catalog

def test (v w : Person) (s g i : Prop) := v=«abaye» ∧ w=«rav-yosef-b-chiyya» ∧ ((i ↔ (g ∨ s)))

theorem criterion (s i : Prop) :
    test «abaye» «rav-yosef-b-chiyya» s True i ∧ test «abaye» «rav-yosef-b-chiyya» s False i ↔ s ∧ i := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (s g : Prop) :
    test «abaye» «rav-yosef-b-chiyya» s g False ↔ ¬s ∧ ¬g := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.ImmersionSpecialCase
