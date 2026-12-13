import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:4:8. Rabbi Yirmeyah identifies admixture and the report in Rabbi Yehoshua ben Levi’s name invokes exposure.
MODEL: Treat the two concerns independently and the stated herd supervision as answering the first only.
-/
namespace Talmud.MilkRationaleSplit
open Catalog

def test (v : Person) (a m s : Prop) := v=«rabbi-yirmeyah» ∧ a ∧ ¬s ∨ v=«rabbi-yehoshua-b-levi» ∧ m

theorem criterion (a m : Prop) :
    test «rabbi-yirmeyah» a m False ∧ ¬test «rabbi-yirmeyah» a m True ∧ test «rabbi-yehoshua-b-levi» a m True ↔ a ∧ m := by
  simp [test,«rabbi-yirmeyah»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (a m s : Prop) (q : test «rabbi-yirmeyah» a m s ↔ test «rabbi-yehoshua-b-levi» a m s) (h : s) :
    ¬m ∧ ¬test «rabbi-yirmeyah» a m s := by
  simp [test,«rabbi-yirmeyah»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.MilkRationaleSplit
