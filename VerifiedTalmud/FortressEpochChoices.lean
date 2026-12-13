import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:1:4. Rabbi Abbahu derives the Joshua-era benchmark. Rabbi Yehoshua ben Korḥa invokes the time of Ahasuerus.
MODEL: Compare only the two dates as criteria for a town itself. Leave aside adjacent places and the subsequent reconciliation.
-/
namespace Talmud.FortressEpochChoices
open Catalog

def test (v : Person) (early later : Prop) := (v=«rabbi-abahu» ∧ early) ∨ (v=«rabbi-yehoshua-b-korha» ∧ later)

theorem criterion (e l : Prop) :
    (test «rabbi-abahu» e l ↔ test «rabbi-yehoshua-b-korha» e l) ↔ (e ↔ l) := by
  simp [test,«rabbi-abahu»,«rabbi-yehoshua-b-korha»] at * <;> grind

theorem boundary (e l : Prop) (h : e → l) :
    (test «rabbi-abahu» e l ∨ test «rabbi-yehoshua-b-korha» e l) ∧ ¬(test «rabbi-abahu» e l ∧ test «rabbi-yehoshua-b-korha» e l) ↔ l ∧ ¬e := by
  simp [test,«rabbi-abahu»,«rabbi-yehoshua-b-korha»] at * <;> grind

end Talmud.FortressEpochChoices
