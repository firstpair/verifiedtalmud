import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 73a:1. Rabbi Yehuda derives priests and Levites jointly, freeing a mention of congregation for converts.
MODEL: Hold fixed the three other uses listed and count distinct textual occurrences needed. Joint use costs one.
-/
namespace Talmud.CongregationBudget
open Catalog

def test (v : Person) (budget other : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 1+other+1≤budget

theorem saving (n k : Nat) :
    (test «rabbi-yehudah-b-ilai» n k ∧ ¬(2+k+1≤n)) ↔ n=k+2 := by
  simp [test] at * <;> omega

theorem five (k : Nat) :
    (test «rabbi-yehudah-b-ilai» 5 k ∧ ¬test «rabbi-yehudah-b-ilai» 5 (k+1)) ↔ k=3 := by
  simp [test] at * <;> omega

end Talmud.CongregationBudget
