import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:1:16. Rabbi Bon bar Hiyya infers rightward motion from the right-hand assistant, met by a leftward alternative.
MODEL: Follow the Hebrew patronymic rather than English Yose ben Abun. Number from the winner and compare the immediate successor at one with the predecessor at n minus one.
-/
namespace Talmud.LotteryRightNeighbor
open Catalog

def test (v : Person) (n x : Nat) := v=«rebbi-abun-b-rebbi-hiyya» ∧ (2≤n ∧ x=1)

theorem criterion (n x : Nat) (q : test «rebbi-abun-b-rebbi-hiyya» n x) :
    (x=n-1 ↔ n=2) := by
  simp [test] at * <;> grind

theorem boundary (n x : Nat) (q : test «rebbi-abun-b-rebbi-hiyya» n x) (h : 2<n) :
    x<n-1 ∧ x+(n-1)=n := by
  simp [test] at * <;> grind

end Talmud.LotteryRightNeighbor
