import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:4:9. Rabbi Eleazar’s two starting dates are qualified by Rabbi Mattaniah when a child was born.
MODEL: Use whole days and compare starting points at day resolution. Without a birth use the first day for purity and the next for impurity. With birth b both start at the birth date t.
-/
namespace Talmud.TwoDayOriginCounts
open Catalog

def test (v w : Person) (b : Prop) (d t x y : Nat) := v=«rabbi-elazar-b-pedat» ∧ w=«rebbi-mattaniah» ∧ ((b ∧ x=t ∧ y=t) ∨ (¬b ∧ x=d ∧ y=d+1))

theorem criterion (b : Prop) (d t x y : Nat) (q : test «rabbi-elazar-b-pedat» «rebbi-mattaniah» b d t x y) :
    (x=y ↔ b) ∧ x≤y ∧ y≤x+1 := by
  simp [test,«rabbi-elazar-b-pedat»,«rebbi-mattaniah»] at * <;> grind

theorem boundary (b : Prop) (d t x y z : Nat) (q : test «rabbi-elazar-b-pedat» «rebbi-mattaniah» b d t x y) (h : y≤z) :
    z-x=z-y+1 ↔ ¬b := by
  simp [test,«rabbi-elazar-b-pedat»,«rebbi-mattaniah»] at * <;> grind

end Talmud.TwoDayOriginCounts
