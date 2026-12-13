import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:5:13. Rabbi Yonah and his colleague restrict the question of counting from the second closure.
MODEL: Count elapsed whole days from first closure. The stricter reading restarts the seven only when transfer was contemplated and occurs within seven. This tests that reading without preferring it.
-/
namespace Talmud.ReburialSecondClosure
open Catalog

def test (v : Person) (i : Prop) (d e : Nat) := v=«rabbi-yonah» ∧ (((i ∧ d<7 ∧ e=d+7) ∨ ((¬i ∨ 7≤d) ∧ e=7)))

theorem criterion (i : Prop) (d e : Nat) (h : test «rabbi-yonah» i d e) :
    7<e ↔ i ∧ 0<d ∧ d<7 := by
  simp [test] at * <;> grind

theorem boundary (i : Prop) (d e : Nat) (h : test «rabbi-yonah» i d e) :
    e≤13 ∧ (e=13 ↔ i ∧ d=6) := by
  simp [test] at * <;> grind

end Talmud.ReburialSecondClosure
