import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 104b:6. Rav Ashi distinguishes give four hundred from write four hundred.
MODEL: Use the implied double inscription for exact integral transfers.
-/
namespace Talmud.DowryDirective
open Catalog

def test (v : Person) (g : Prop) (n x y : Nat) := v=«rav-ashi» ∧ (y=2*x ∧ (g ∧ n=x ∨ ¬g ∧ n=y))

theorem criterion (n x y : Nat) (h : test «rav-ashi» True n x y) (a : Nat) (q : test «rav-ashi» False n a n) :
    x=2*a ∧ y=4*a := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    test «rav-ashi» False 400 x y ↔ x=200 ∧ test «rav-ashi» True 400 y 800 := by
  simp [test] at * <;> grind

end Talmud.DowryDirective
