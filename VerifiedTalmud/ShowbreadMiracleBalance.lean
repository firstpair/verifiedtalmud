import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 21a:7. Rabbi Yehoshua ben Levi’s warm showbread supplies the missing miracle after consistent grouping.
MODEL: Start with three disqualification and two swallowing entries plus an arbitrary untouched remainder. Replace each group by one and add two new entries, then count the separate showbread sign.
-/
namespace Talmud.ShowbreadMiracleBalance
open Catalog

def test (v : Person) (u x : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (u+3+2=u+1+1+2+x)

theorem criterion (u x : Nat) (q : test «rabbi-yehoshua-b-levi» u x) :
    x=1 ∧ u+1+1+2<u+3+2 := by
  simp [test] at * <;> grind

theorem boundary (u x n : Nat) (q : test «rabbi-yehoshua-b-levi» u x) (k : n=u+3+2) :
    (n=10 ↔ u=5) ∧ u+1+2+2+x=n+1 := by
  simp [test] at * <;> grind

end Talmud.ShowbreadMiracleBalance
