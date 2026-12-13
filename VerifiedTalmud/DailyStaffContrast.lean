import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 27a:12-13. Rabbi Elazar’s reported difficulty contrasts six for a lamb with twenty-four for a bull.
MODEL: Aggregate independent teams without overlap. Test staffing arithmetic, not the textual resolution.
-/
namespace Talmud.DailyStaffContrast
open Catalog

def test (v : Person) (lambs bulls priests : Nat) := v=«rabbi-elazar-b-pedat» ∧ priests=6*lambs+24*bulls

theorem exchange (l b p k : Nat) (h : test «rabbi-elazar-b-pedat» l b p) :
    test «rabbi-elazar-b-pedat» (l+4*k) (b-k) p ↔ k≤b := by
  simp [test] at * <;> omega

theorem recover (l b p x y : Nat) (h : test «rabbi-elazar-b-pedat» l b p) (k : test «rabbi-elazar-b-pedat» x y p) (e : l+b=x+y) :
    l=x ∧ b=y := by
  simp [test] at * <;> omega

end Talmud.DailyStaffContrast
