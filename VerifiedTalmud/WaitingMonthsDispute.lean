import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 42b:5-6. For the listed cases Rabbi Meir requires three months and Rabbi Yehuda allows immediate remarriage.
MODEL: Measure whole months elapsed and test only the stated waiting condition. Do not treat the two reported opinions as the later ruling.
-/
namespace Talmud.WaitingMonthsDispute
open Catalog

def test (v : Person) (n : Nat) := (v=«rabbi-meir» ∧ 3≤n) ∨ v=«rabbi-yehudah-b-ilai»

theorem criterion (n : Nat) :
    (test «rabbi-yehudah-b-ilai» n ∧ ¬test «rabbi-meir» n) ↔ n≤2 := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (n k : Nat) (q : ¬test «rabbi-meir» n) :
    (test «rabbi-meir» (n+k) ↔ test «rabbi-yehudah-b-ilai» (n+k)) ↔ 3-n≤k ∧ 0<k := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.WaitingMonthsDispute
