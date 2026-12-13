import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 128b:4-5. Rabbi Zeira contrasts extracting an entire corner stone with demolishing only one owner’s share.
MODEL: Measure the shares additively. This contrast does not settle the separate question of a handle for impurity.
-/
namespace Talmud.JointCornerExtraction
open Catalog

def test (v : Person) (e : Prop) (x y n : Nat) := v=«rav-zera» ∧ ((e ∧ n=x+y ∨ ¬e ∧ n=x))

theorem criterion (x y a b : Nat) (p : test «rav-zera» True x y a) (q : test «rav-zera» False x y b) :
    b≤a ∧ a-b=y := by
  simp [test] at * <;> grind

theorem boundary (x y a b : Nat) (p : test «rav-zera» True x y a) (q : test «rav-zera» False x y b) :
    a>2*b ↔ x<y := by
  simp [test] at * <;> grind

end Talmud.JointCornerExtraction
