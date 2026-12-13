import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 3:3:1-2. Rabbi Yoḥanan requires no passersby and Rabbi Yehoshua ben Levi fewer than three.
MODEL: Test the initial on-the-spot definitions alone, without independent identification, disputed passersby or competing copies.
-/
namespace Talmud.RecoveryTraffic
open Catalog

def test (v : Person) (passed : Nat) := passed<(if v=«rabbi-yochanan-b-napacha» then 1 else 3)

theorem dispute (n : Nat) :
    (test «rabbi-yehoshua-b-levi» n ∧ ¬test «rabbi-yochanan-b-napacha» n) ↔ n=1 ∨ n=2 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»] at * <;> omega

theorem join (a b : Nat) (h : test «rabbi-yehoshua-b-levi» a) (k : test «rabbi-yehoshua-b-levi» b) :
    ¬test «rabbi-yehoshua-b-levi» (a+b) ↔ (a=2 ∧ 0<b) ∨ (b=2 ∧ 0<a) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»] at * <;> omega

end Talmud.RecoveryTraffic
