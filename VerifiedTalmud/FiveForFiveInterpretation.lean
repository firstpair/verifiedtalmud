import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 8:3:3. Zeira’s reported money condition is explained through five for five rather than either unequal exchange.
MODEL: Generalize the contrast only as an equal-value illustration with positive amounts. No conclusion on other requirements.
-/
namespace Talmud.FiveForFiveInterpretation
open Catalog

def test (v : Person) (x y : Nat) := v=«rav-zera» ∧ (0<x ∧ x=y)

theorem criterion (x y : Nat) (h : 0<x) :
    ¬test «rav-zera» x y ↔ x<y ∨ y<x := by
  simp [test] at * <;> grind

theorem boundary (x y a b : Nat) (h : test «rav-zera» x y) (q : test «rav-zera» a b) :
    test «rav-zera» (x+a) (y+b) ∧ ¬test «rav-zera» (x+a) y := by
  simp [test] at * <;> grind

end Talmud.FiveForFiveInterpretation
