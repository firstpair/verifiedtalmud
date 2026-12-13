import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 8:8:3. Rabbi Jacob bar Aḥa transmits four by four and ten-high partitions. A second report permits lower partitions.
MODEL: Hold the opening dimensions fixed under both readings. Measure whole handbreadths. No conclusion about pouring.
-/
namespace Talmud.BalconyPartitionComparison
open Catalog

def test (v : Person) (length width height : Nat) (strict : Prop) := v=«rabbi-yaakov-b-acha» ∧ 4≤length ∧ 4≤width ∧ (strict → 10≤height)

theorem criterion (l w h : Nat) :
    test «rabbi-yaakov-b-acha» l w h False ∧ ¬test «rabbi-yaakov-b-acha» l w h True ↔ 4≤min l w ∧ h<10 := by
  simp [test] at * <;> grind

theorem boundary (l w h k : Nat) (p : test «rabbi-yaakov-b-acha» l w h False) :
    test «rabbi-yaakov-b-acha» l w (h+k) True ↔ 10-h≤k := by
  simp [test] at * <;> grind

end Talmud.BalconyPartitionComparison
