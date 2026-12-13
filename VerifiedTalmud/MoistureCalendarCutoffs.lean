import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:1:2. Rabbi Meir’s moisture criterion is contrasted with Rabbi Shimon’s account of agreement until Shavuot.
MODEL: For the two formulations compare a moisture cutoff m and the holiday cutoff h on the same ordered day scale. Use exclusive cutoffs for comparison without fixing their calendar values.
-/
namespace Talmud.MoistureCalendarCutoffs
open Catalog

def test (v : Person) (m h t : Nat) := v=«rabbi-meir» ∧ t<m ∨ v=«shimon-bar-yochai» ∧ t<h

theorem criterion (m h t : Nat) :
    test «rabbi-meir» m h t ∧ ¬test «shimon-bar-yochai» m h t ↔ h≤t ∧ t<m := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (m h : Nat) :
    (test «rabbi-meir» m h h ∨ test «shimon-bar-yochai» m h m) ↔ m≠h := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.MoistureCalendarCutoffs
