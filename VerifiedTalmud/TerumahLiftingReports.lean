import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:7:10. Rabbi Meir and Rabbi Yehuda give different reports of Rabbi Eliezer while retaining Rabbi Joshua’s permissive verdict.
MODEL: Record the two rulings together under each reporter. For Rabbi Akiva compare only his own decision with Rabbi Joshua’s common answer.
-/
namespace Talmud.TerumahLiftingReports
open Catalog

def test (v : Person) (k e j : Prop) := j ∧ ((v=«rabbi-meir» ∨ v=«rabbi-akiva») ∧ (e ↔ ¬k) ∨ v=«rabbi-yehudah-b-ilai» ∧ ¬e)

theorem criterion (k e j : Prop) (h : test «rabbi-meir» k e j) :
    test «rabbi-yehudah-b-ilai» k e j ↔ k := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabbi-akiva»] at * <;> grind

theorem boundary (k e j : Prop) (q : test «rabbi-akiva» k e j) :
    test «rabbi-meir» k e j ∧ ((e ↔ j) ↔ ¬k) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabbi-akiva»] at * <;> grind

end Talmud.TerumahLiftingReports
