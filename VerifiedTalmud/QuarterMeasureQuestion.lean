import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 8:1:9. Isaac bar Cahana raises the quarter-log boundary previously reported by Joshua ben Levi.
MODEL: Read up to inclusively as contrasted with more. Use a log of four equal positive parts and test this carcass impurity alone.
-/
namespace Talmud.QuarterMeasureQuestion
open Catalog

def test (v : Person) (unit amount : Nat) := (v=«rebbi-isaac-b-cahana» ∨ v=«rabbi-yehoshua-b-levi») ∧ unit>0 ∧ amount≤unit

theorem criterion (u a : Nat) (h : test «rebbi-isaac-b-cahana» u a) :
    test «rabbi-yehoshua-b-levi» u (a+1) ↔ a<u := by
  simp [test,«rebbi-isaac-b-cahana»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (u a b : Nat) (h : test «rebbi-isaac-b-cahana» u a) (k : test «rabbi-yehoshua-b-levi» u b) :
    ¬test «rabbi-yehoshua-b-levi» u (a+b) ↔ u-a<b ∧ u-b<a := by
  simp [test,«rebbi-isaac-b-cahana»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.QuarterMeasureQuestion
