import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 6:4:2. The Gemara reconciles Rabbi Yehuda’s positions by the possibility of later vindication and harassment.
MODEL: Test this rationale for protecting a woman’s privacy, without making it the sole legal ground.
-/
namespace Talmud.DignityContexts
open Catalog

def test (v : Person) (cleared risk : Prop) := v=«rabbi-yehudah-b-ilai» ∧ cleared ∧ risk

theorem criterion (c r x y : Prop) (h : test «rabbi-yehudah-b-ilai» c r) :
    ¬test «rabbi-yehudah-b-ilai» x y ↔ (c ∧ ¬x) ∨ (r ∧ ¬y) := by
  simp [test] at * <;> grind

theorem boundary (c r x y : Prop) :
    (test «rabbi-yehudah-b-ilai» c r ∨ test «rabbi-yehudah-b-ilai» x y) ∧ ¬test «rabbi-yehudah-b-ilai» c y ∧ ¬test «rabbi-yehudah-b-ilai» x r ↔ (c ∧ r ∧ ¬x ∧ ¬y) ∨ (x ∧ y ∧ ¬c ∧ ¬r) := by
  simp [test] at * <;> grind

end Talmud.DignityContexts
