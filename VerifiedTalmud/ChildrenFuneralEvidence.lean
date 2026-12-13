import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 121b:9-12. Rav Yehuda reports Samuel’s return-from-funeral reading and the discussion requires corroborating particulars.
MODEL: Test the two objections separately. Return excludes a merely announced plan, details of sages and eulogists address play. No general evidentiary ruling.
-/
namespace Talmud.ChildrenFuneralEvidence
open Catalog

def test (v w : Person) (r s e : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (r ∧ s ∧ e)

theorem criterion (r s e : Prop) (q : r) :
    ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» r s e ↔ ¬s ∨ ¬e := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r s : Prop) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» r s True ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» r s False ↔ r ∧ s := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.ChildrenFuneralEvidence
