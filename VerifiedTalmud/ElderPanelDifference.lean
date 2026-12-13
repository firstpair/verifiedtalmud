import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 13b:6. Rabbi Yehuda counts two plurals while Rabbi Shimon counts one and both avoid even panels.
MODEL: Compare the resulting numerical minima for eligible odd panels.
-/
namespace Talmud.ElderPanelDifference
open Catalog

def test (v : Person) (n : Nat) := n%2=1 ∧ (v=«rabbi-yehudah-b-ilai» ∧ 4≤n ∨ v=«shimon-bar-yochai» ∧ 2≤n)

theorem criterion (n : Nat) :
    test «shimon-bar-yochai» n ∧ ¬test «rabbi-yehudah-b-ilai» n ↔ n=3 := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> omega

theorem boundary (n : Nat) :
    test «shimon-bar-yochai» n ↔ test «rabbi-yehudah-b-ilai» (n+2) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> omega

end Talmud.ElderPanelDifference
