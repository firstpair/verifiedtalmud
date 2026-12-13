import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 8:3:5. Rabbi Yehuda’s account of Moses’ oil contrasts twelve log with multiple demands and losses.
MODEL: Count in integral log. Model ordinary conservation to exhibit the shortfall behind the wonder narrative, without claiming physical verification.
-/
namespace Talmud.OilBudgetObjection
open Catalog

def test (v w : Person) (d l x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«moses» ∧ (d+l≤12+x)

theorem criterion (d l x : Nat) (h : test «rabbi-yehudah-b-ilai» «moses» d l x) (q : 12<d) :
    l<x ∧ 12+x-l≥d := by
  simp [test,«rabbi-yehudah-b-ilai»,«moses»] at * <;> grind

theorem boundary (d l : Nat) (h : 12≤d) :
    test «rabbi-yehudah-b-ilai» «moses» d l (d-12+l) ∧ ¬test «rabbi-yehudah-b-ilai» «moses» d l 0 ↔ 12<d+l := by
  simp [test,«rabbi-yehudah-b-ilai»,«moses»] at * <;> grind

end Talmud.OilBudgetObjection
