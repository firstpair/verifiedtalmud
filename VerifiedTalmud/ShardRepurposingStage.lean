import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 124b:9-13. Rav Yehuda reports Shmuel’s initial distinction between breakage before and during Shabbat.
MODEL: Track permission to move a shard of a formerly movable vessel on the stricter and broader readings. During Shabbat assume preparation through the original vessel for the useful shards at issue. This is the initial explanation only.
-/
namespace Talmud.ShardRepurposingStage
open Catalog

def test (v w : Person) (d s u o : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (u ∧ (d ∨ ¬s ∨ o))

theorem criterion (d u o : Prop) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» d False u o ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» d True u o ↔ u ∧ ¬d ∧ ¬o := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s u o : Prop) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» True s u o ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» False s u o ↔ s ∧ u ∧ ¬o := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.ShardRepurposingStage
