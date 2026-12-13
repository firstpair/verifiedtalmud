import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 51a:3-4. Rava describes two animals emerging together in the tenth position and designated jointly.
MODEL: Represent the unresolved tenth and eleventh by distinct positions x and y in the two-position interval. Track actual order only, leaving the separate consecration by error argument intact.
-/
namespace Talmud.TitheDoubleExit
open Catalog

def test (v : Person) (x y : Nat) := v=«rava» ∧ (10≤x ∧ x≤11 ∧ 10≤y ∧ y≤11 ∧ x≠y)

theorem criterion (x y : Nat) (h : test «rava» x y) :
    x+y=21 ∧ test «rava» y x ∧ (x=10 ↔ y=11) := by
  simp [test] at * <;> omega

theorem boundary (x y z : Nat) (h : test «rava» x y) (q : test «rava» x z) :
    y=z ∧ ¬test «rava» y z := by
  simp [test] at * <;> omega

end Talmud.TitheDoubleExit
