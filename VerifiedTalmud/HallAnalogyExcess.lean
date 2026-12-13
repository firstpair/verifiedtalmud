import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:1:2. The hall analogy proposed for Yehuda reaches forty cubits while reports extend even to fifty and a hundred.
MODEL: Compare that geometric ceiling with any higher reported example treated as permitting heights up to it. No absolute upper limit inferred.
-/
namespace Talmud.HallAnalogyExcess
open Catalog

def test (v : Person) (cap height : Nat) := v=«rabbi-yehudah-b-ilai» ∧ height≤cap

theorem criterion (c h : Nat) :
    test «rabbi-yehudah-b-ilai» c h ∧ ¬test «rabbi-yehudah-b-ilai» 40 h ↔ 40<h ∧ h≤c := by
  simp [test] at * <;> grind

theorem boundary (h : Nat) :
    test «rabbi-yehudah-b-ilai» 100 h ∧ ¬test «rabbi-yehudah-b-ilai» 50 h → ¬test «rabbi-yehudah-b-ilai» 40 (h-10) ∧ test «rabbi-yehudah-b-ilai» 100 (h-10) := by
  simp [test] at * <;> grind

end Talmud.HallAnalogyExcess
