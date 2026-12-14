import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 101b:3-6. Rabbi Meir differentiates storage of the key by height, while the Sages also allow threshold storage above ten.
MODEL: Compare the threshold route. Exclude exactly ten since both sides of the stated contrast are strict. Model the window exclusion by both dimensions reaching four.
-/
namespace Talmud.ThresholdKeyHeight
open Catalog

def test (v : Person) (h : Nat) := v=«rabbi-meir» ∧ (h<10)

theorem criterion (h k : Nat) (p : test «rabbi-meir» h) :
    (¬test «rabbi-meir» (h+k) ∧ h+k≠10 ↔ 11-h≤k ∧ 2≤k) := by
  simp [test] at * <;> grind

theorem boundary (h x y : Nat) (p : 10<h) :
    ¬test «rabbi-meir» h ∧ ¬(4≤x ∧ 4≤y) ↔ min x y<4 := by
  simp [test] at * <;> grind

end Talmud.ThresholdKeyHeight
