import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:3:1. The teacher may locate the pupils’ place but may not read by candlelight.
MODEL: Test the scope of the exception using supervision, looking for the place and independent reading.
-/
namespace Talmud.TeacherCandleException
open Catalog

def test (t l r : Prop) := t ∧ l ∧ ¬r

theorem criterion (t l r : Prop) :
    t ∧ l ∧ ¬test t l r ↔ t ∧ l ∧ r := by
  simp [test] at * <;> grind

theorem boundary (t l r s : Prop) :
    test t l (r ∨ s) ↔ test t l r ∧ test t l s := by
  simp [test] at * <;> grind

end Talmud.TeacherCandleException
