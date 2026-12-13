import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:4:6. Rabbi Yehoshua ben Levi transmits a special precedence for clothing a fellow’s wife over supporting a commoner.
MODEL: Within the mixed case compare the two candidates only. Model the reported dignity exception using both qualifications and apply the ordinary sustenance priority outside that pair. Leave Antigonos unexpanded.
-/
namespace Talmud.FellowClothingPrecedence
open Catalog

def test (v : Person) (f c : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (f ∧ c)

theorem criterion (f c : Prop) :
    (¬test «rabbi-yehoshua-b-levi» f c ∧ test «rabbi-yehoshua-b-levi» True c) ↔ ¬f ∧ c := by
  simp [test] at * <;> grind

theorem boundary (f c : Prop) (_h : ¬test «rabbi-yehoshua-b-levi» f c) :
    (¬test «rabbi-yehoshua-b-levi» True c ∧ ¬test «rabbi-yehoshua-b-levi» f True) ↔ ¬f ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.FellowClothingPrecedence
