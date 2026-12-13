import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:2:22. Rabbi Meir gives three handbreadths and Rabbi Yehuda distinguishes three successive rains.
MODEL: Test each fall separately with integral depths.
-/
namespace Talmud.RainOrdinalThresholds
open Catalog

def test (v : Person) (i x : Nat) := 1≤i ∧ i≤3 ∧ (v=«rabbi-meir» ∧ 3≤x ∨ v=«rabbi-yehudah-b-ilai» ∧ i≤x)

theorem criterion (i x : Nat) :
    test «rabbi-yehudah-b-ilai» i x ∧ ¬test «rabbi-meir» i x ↔ 0<i ∧ i≤x ∧ x<3 := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rabbi-yehudah-b-ilai» 1 a) (k : test «rabbi-yehudah-b-ilai» 2 b) (q : test «rabbi-yehudah-b-ilai» 3 c) :
    a+b+c≤6 ↔ a=1 ∧ b=2 ∧ c=3 := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.RainOrdinalThresholds
