import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 2:3:10. Rabbi Yonah reports Rabbi Meisha and an unnamed colleague without identifying who makes which inference.
MODEL: Compare statements about impure first fruits and early first tithe. Each flag records attribution to Meisha or his colleague in that order, without deciding either underlying rule.
-/
namespace Talmud.ImpureFruitReport
open Catalog

def test (v w : Person) (a b c d : Prop) := v=«rabbi-yonah» ∧ w=«rabbi-meyasha» ∧ ((a ∧ ¬b ∧ ¬c ∧ d) ∨ (¬a ∧ b ∧ c ∧ ¬d))

theorem criterion (a b c d : Prop) (h : test «rabbi-yonah» «rabbi-meyasha» a b c d) :
    (a ↔ d) ∧ (b ↔ c) ∧ ¬(a ↔ c) := by
  simp [test,«rabbi-yonah»,«rabbi-meyasha»] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rabbi-yonah» «rabbi-meyasha» a b c d) :
    test «rabbi-yonah» «rabbi-meyasha» c d a b ∧ ¬test «rabbi-yonah» «rabbi-meyasha» a d c b := by
  simp [test,«rabbi-yonah»,«rabbi-meyasha»] at * <;> grind

end Talmud.ImpureFruitReport
