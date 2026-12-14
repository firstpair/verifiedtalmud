import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117a:7. Rav Yehuda reports Shmuel’s discussion of the occasions for Hallel.
MODEL: Model the prophetic ordinance for appointed times and deliverance from distress. Distinguish a crisis in progress from its resolution and assume no independent trigger.
-/
namespace Talmud.HallelOccasionOverlap
open Catalog

def test (v w : Person) (p c d : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (p ∨ (c ∧ d))

theorem criterion (p c : Prop) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» p c True ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» p c False ↔ c ∧ ¬p := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (p c d : Prop) (h : test «rav-yehudah-b-yechezkel» «shmuel-(amora)» p c d) :
    (¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» False c d → p) ∧ (¬p → c ∧ d) := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.HallelOccasionOverlap
