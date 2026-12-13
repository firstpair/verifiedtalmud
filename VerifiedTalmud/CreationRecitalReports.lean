import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 119b:2. Rava or Rabbi Yehoshua ben Levi is credited with the requirement even in solitary prayer.
MODEL: Keep transmission alternatives separate. Model breach during Sabbath evening prayer as omission whether a congregation is present or one prays alone, without deciding the report or treating reward as a converse.
-/
namespace Talmud.CreationRecitalReports
open Catalog

def test (v : Person) (s c r o : Prop) := (v=«rava» ∧ ¬s ∨ v=«rabbi-yehoshua-b-levi» ∧ s) ∧ (c ∨ r) ∧ ¬o

theorem criterion (s c r o : Prop) :
    test «rava» s c r o ∨ test «rabbi-yehoshua-b-levi» s c r o ↔ (c ∨ r) ∧ ¬o := by
  simp [test,«rava»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (s o : Prop) :
    (test «rava» s False True o ↔ test «rabbi-yehoshua-b-levi» s True False o) ↔ o := by
  simp [test,«rava»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.CreationRecitalReports
