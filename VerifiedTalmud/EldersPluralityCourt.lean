import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:2:36. Rabbi Shimon counts one plural and Rabbi Yehuda two, then adds one to avoid an even court.
MODEL: Count two per plural and one additional member. Compare majority requirements of the resulting panels.
-/
namespace Talmud.EldersPluralityCourt
open Catalog

def test (v : Person) (p n : Nat) := n=2*p+1 ∧ (v=«shimon-bar-yochai» ∧ p=1 ∨ v=«rabbi-yehudah-b-ilai» ∧ p=2)

theorem criterion (p q m n : Nat) (h : test «shimon-bar-yochai» p m) (k : test «rabbi-yehudah-b-ilai» q n) :
    n=m+2 ∧ n/2+1=m := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem boundary (p n k : Nat) (q : test «shimon-bar-yochai» p n ∨ test «rabbi-yehudah-b-ilai» p n) :
    (n<2*k ↔ p+1≤k) ∧ (n%2=1) := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> omega

end Talmud.EldersPluralityCourt
