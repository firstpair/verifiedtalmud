import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:7:8. Confession in each earlier service does not discharge the later service.
MODEL: Count evening through closing prayer as five separate stations. Track repetitions at one station and the number of distinct other stations covered, omitting the separate discussion of the eve.
-/
namespace Talmud.ConfessionServices
open Catalog

def test (r o : Nat) := 0<r ∧ o≤4 ∧ o+1=5

theorem criterion (r o : Nat) (h : 0<r) (k : o≤4) :
    5≤r+o ∧ ¬test r o ↔ o<4 ∧ 5-o≤r := by
  simp [test] at * <;> grind

theorem boundary (r o : Nat) (h : 0<r) (k : o≤4) :
    test r (o+1) ∧ ¬test (r+1) o ↔ o=3 := by
  simp [test] at * <;> grind

end Talmud.ConfessionServices
