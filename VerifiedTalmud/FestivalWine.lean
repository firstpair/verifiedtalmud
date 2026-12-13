import VerifiedTalmud.Catalog
/-! SOURCE Beitzah 12b:9–10,13. DISPUTE Two reports about which gift occasioned a disagreement between the schools. MODELING Fix the permissive school, then vary the report. The ruling is reported by Rav Yosef to Rav Tovi. -/
namespace Talmud.FestivalWine
open Catalog

inductive Gift where | portion | terumah
open Gift
def allows (yoseReport hillel : Prop) (g : Gift) :=
  (yoseReport ∧ (g = portion ∨ hillel)) ∨ (¬yoseReport ∧ g = portion ∧ hillel)
def decision (authority view : Person) (report : Prop) := authority = «shmuel-(amora)» ∧ view = «rabbi-yose-b-chalafta» ∧ report
theorem switched (r : Prop) (g : Gift) : (allows r True g ∧ ¬allows r False g) ↔
    (r ∧ g = terumah ∨ ¬ r ∧ g = portion) := by
  cases g <;> by_cases r1 : r <;> simp [allows,r1]
theorem wine (r school : Prop) (h : decision «shmuel-(amora)» «rabbi-yose-b-chalafta» r) :
    allows r school terumah ↔ school := by simp [allows,h.2.2]
theorem identify (r : Prop) : allows r True terumah ↔ decision «shmuel-(amora)» «rabbi-yose-b-chalafta» r := by
  simp [allows,decision]
theorem contrast : allows True True portion ∧ allows False True portion ∧
    allows True True terumah ∧ ¬ allows False True terumah := by simp [allows]

end Talmud.FestivalWine
