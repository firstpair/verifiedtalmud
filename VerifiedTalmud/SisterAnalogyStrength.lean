import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:1:11. Rabbi Zeira transmits Rabbi Yose bar Hanina’s argument from the wife’s sister to persistently prohibited relatives.
MODEL: Model the asserted ordering of prohibitions as a transfer from the case with possible later permission to the stronger case. Do not reverse this ordering.
-/
namespace Talmud.SisterAnalogyStrength
open Catalog

def test (v w : Person) (s p t : Prop) := v=«rav-zera» ∧ w=«rabbi-yose-b-chanina» ∧ ((t → s → p))

theorem criterion (s p t : Prop) :
    (test «rav-zera» «rabbi-yose-b-chanina» s p t ∧ ¬test «rav-zera» «rabbi-yose-b-chanina» s p True) ↔ s ∧ ¬p ∧ ¬t := by
  simp [test,«rav-zera»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (s p t : Prop) (q : test «rav-zera» «rabbi-yose-b-chanina» s p t) (h : t) :
    (¬p → ¬s) ∧ (test «rav-zera» «rabbi-yose-b-chanina» p s t ↔ (s ↔ p)) := by
  simp [test,«rav-zera»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.SisterAnalogyStrength
