import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:1:9. Rabbi Shimon counts one pair and Rabbi Yehuda two, then each adds one to avoid an even court.
MODEL: Count votes for a strict majority within the respective completed panels.
-/
namespace Talmud.OddElderPanels
open Catalog

def test (v : Person) (yes no : Nat) := v=«shimon-bar-yochai» ∧ yes+no=2+1 ∨ v=«rabbi-yehudah-b-ilai» ∧ yes+no=2+2+1

theorem criterion (a b : Nat) (h : test «shimon-bar-yochai» a b) :
    (a>b ↔ 2≤a) ∧ a≠b := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «shimon-bar-yochai» a b) (k : test «rabbi-yehudah-b-ilai» (a+c) (b+d)) :
    (a>b ∧ ¬a+c>b+d) ↔ a=2 ∧ d=2 := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.OddElderPanels
