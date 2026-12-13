import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:9:2. Rabbi Meir’s gatehouse directions depend on the side and the ten-handbreadth threshold.
MODEL: For a high lock, test access through a lodge on the selected side. Compare the lower threshold procedure separately and leave equality open.
-/
namespace Talmud.LockHeightAlternatives
open Catalog

def test (v : Person) (i o x : Prop) (h : Nat) := v=«rabbi-meir» ∧ (10<h ∧ (x ∧ i ∨ ¬x ∧ o))

theorem criterion (i o : Prop) (h : Nat) :
    test «rabbi-meir» i o True h ∧ test «rabbi-meir» i o False h ↔ 10<h ∧ i ∧ o := by
  simp [test] at * <;> grind

theorem boundary (i o : Prop) (h : Nat) (q : h≠10) :
    ¬test «rabbi-meir» i o True h ∧ ¬test «rabbi-meir» i o False h ↔ h<10 ∨ ¬i ∧ ¬o := by
  simp [test] at * <;> grind

end Talmud.LockHeightAlternatives
