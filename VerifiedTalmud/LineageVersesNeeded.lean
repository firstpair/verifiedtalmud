import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 23a:8-9. Two separate features explain why Rabbi Yose son of Rabbi Yehuda needs both verses.
MODEL: For the proposed single-feature readings let the exclusion turn on either absence of recognized lineage or lack of commandment obligations. The two cited cases have opposite profiles.
-/
namespace Talmud.LineageVersesNeeded
open Catalog

def test (v : Person) (l m a b : Prop) := v=«rabbi-yose-b-yehudah» ∧ ((a ∧ ¬l ∨ b ∧ ¬m))

theorem criterion (a b : Prop) :
    test «rabbi-yose-b-yehudah» False True a b ∧ test «rabbi-yose-b-yehudah» True False a b ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (l m a b : Prop) (h : test «rabbi-yose-b-yehudah» False True a b) (q : test «rabbi-yose-b-yehudah» True False a b) :
    ¬test «rabbi-yose-b-yehudah» l m a b ↔ l ∧ m := by
  simp [test] at * <;> grind

end Talmud.LineageVersesNeeded
