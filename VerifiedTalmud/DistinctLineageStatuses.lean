import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 44b:13. The corrected report distinguishes Rabbi Yehoshua’s rejection of one lineage designation from retention of a separate disability.
MODEL: Test the cited class only. The two flags are legally distinct in the argument.
-/
namespace Talmud.DistinctLineageStatuses
open Catalog

def test (v : Person) (designation disability : Prop) := v=«rabbi-yehoshua-b-hananyah» ∧ ¬designation ∧ disability

theorem invalid (m d : Prop) :
    test «rabbi-yehoshua-b-hananyah» m d ↔ ¬(¬m → ¬d) := by
  simp [test] at * <;> grind

theorem direction (m d : Prop) (h : test «rabbi-yehoshua-b-hananyah» m d) :
    (m → d) ∧ ¬(d → m) := by
  simp [test] at * <;> grind

end Talmud.DistinctLineageStatuses
