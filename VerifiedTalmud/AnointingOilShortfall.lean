import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:23. Rabbi Yehuda bar Ilai describes the twelve log of Moses’ oil as insufficient even before absorption yet remaining intact.
MODEL: In a deliberately ordinary conservation test let d exceed twelve for the initial demand, a be absorption, x extra supply and r amount left. Use whole log as a hypothetical scale, not a historical estimate.
-/
namespace Talmud.AnointingOilShortfall
open Catalog

def test (v w : Person) (d a x r : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«moses» ∧ (12<d ∧ 12+x=d+a+r)

theorem criterion (d a x r : Nat) (q : test «rabbi-yehudah-b-ilai» «moses» d a x r) :
    a+r<x ∧ ¬test «rabbi-yehudah-b-ilai» «moses» d a 0 r := by
  simp [test,«rabbi-yehudah-b-ilai»,«moses»] at * <;> grind

theorem boundary (d a x r : Nat) (q : test «rabbi-yehudah-b-ilai» «moses» d a x r) :
    (r=12 ↔ x=d+a) ∧ (12≤r → 13+a≤x) := by
  simp [test,«rabbi-yehudah-b-ilai»,«moses»] at * <;> grind

end Talmud.AnointingOilShortfall
