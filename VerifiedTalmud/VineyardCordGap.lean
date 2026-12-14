import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:1:6. Rabbi Jonah distinguishes the inner rope’s allowance from actual contact outside.
MODEL: Use nonnegative integer subdivisions of a handbreadth. Read within as strictly less and compare hypothetical equal gaps.
-/
namespace Talmud.VineyardCordGap
open Catalog

def test (v : Person) (i : Prop) (g h : Nat) := v=«rabbi-yonah» ∧ (0<h ∧ (g=0 ∨ i ∧ g<h))

theorem criterion (g h : Nat) :
    test «rabbi-yonah» True g h ∧ ¬test «rabbi-yonah» False g h ↔ 0<g ∧ g<h := by
  simp [test] at * <;> grind

theorem boundary (g h d : Nat) (q : test «rabbi-yonah» True g h) :
    test «rabbi-yonah» False (g-d) h ↔ g≤d := by
  simp [test] at * <;> grind

end Talmud.VineyardCordGap
