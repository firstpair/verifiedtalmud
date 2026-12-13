import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 150a:5. The three gift formulas progressively include utensils, grain with the upper stone, and the lower stone.
MODEL: Use disjoint subtotal values a, b and c for the three increments. Assume no other disputed items. Test the amount received under a formula of rank r.
-/
namespace Talmud.MovableGiftScope
open Catalog

def test (r a b c x : Nat) := (r=1 ∧ x=a) ∨ (r=2 ∧ x=a+b) ∨ (r=3 ∧ x=a+b+c)

theorem criterion (a b c x : Nat) :
    test 1 a b c x ∧ test 3 a b c x ↔ b=0 ∧ c=0 ∧ x=a := by
  simp [test] at * <;> grind

theorem boundary (a b c x y : Nat) (h : test 2 a b c x) (q : test 3 a b c y) :
    y-x=c ∧ (a<x ∧ x<y ↔ 0<b ∧ 0<c) := by
  simp [test] at * <;> grind

end Talmud.MovableGiftScope
