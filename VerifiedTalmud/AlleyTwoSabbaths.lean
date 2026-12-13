import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:4:7. Rabbi Yohanan’s restrictive reading extends the lost-boundary prohibition to both current and following Sabbath.
MODEL: Count affected Sabbaths in an observation window containing one or both named occasions. No extension beyond the second is assumed. Compare with a prospective-only hypothesis p.
-/
namespace Talmud.AlleyTwoSabbaths
open Catalog

def test (v : Person) (p : Prop) (x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<x ∧ x≤2 ∧ (p → y+1=x) ∧ (¬p → y=x))

theorem criterion (x a b : Nat) (q : test «rabbi-yochanan-b-napacha» True x a) (k : test «rabbi-yochanan-b-napacha» False x b) :
    b=a+1 ∧ (a=0 ↔ x=1) := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    test «rabbi-yochanan-b-napacha» False x y ∧ test «rabbi-yochanan-b-napacha» True (x+1) y ↔ x=1 ∧ y=1 := by
  simp [test] at * <;> grind

end Talmud.AlleyTwoSabbaths
