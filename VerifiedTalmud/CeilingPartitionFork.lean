import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 72a:8. Rabbi Hiyya and Rabbi Shimon son of Rabbi disagree where the houses divide over partitions.
MODEL: Do not assign the two versions. Let a locate the dispute at ceiling height, r indicate reaching it, and s indicate separate contributions. Allow either result precisely within the dispute.
-/
namespace Talmud.CeilingPartitionFork
open Catalog

def test (v w : Person) (a r s : Prop) := v=«rabbi-chiyya» ∧ w=«rabbi-shimon-b-rabbi» ∧ ((a ∧ ¬r → ¬s) ∧ (¬a ∧ r → s))

theorem criterion (a r : Prop) :
    test «rabbi-chiyya» «rabbi-shimon-b-rabbi» a r True ∧ test «rabbi-chiyya» «rabbi-shimon-b-rabbi» a r False ↔ (a ↔ r) := by
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-rabbi»] at * <;> grind

theorem boundary (a s : Prop) (h : test «rabbi-chiyya» «rabbi-shimon-b-rabbi» a True s) (k : test «rabbi-chiyya» «rabbi-shimon-b-rabbi» a False s) :
    ¬(a ↔ s) := by
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-rabbi»] at * <;> grind

end Talmud.CeilingPartitionFork
