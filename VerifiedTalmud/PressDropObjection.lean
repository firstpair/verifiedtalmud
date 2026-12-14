import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:5:3. Rabbi Zeira suggests distinguishing the press from work which has not already displaced every drop.
MODEL: Measure remaining displacements by counts of distinct drops, ignoring later flow. This is only the suggested distinction in the school dispute.
-/
namespace Talmud.PressDropObjection
open Catalog

def test (v : Person) (d n : Nat) := v=«rav-zera» ∧ (d≤n ∧ n-d=0)

theorem criterion (d n x y : Nat) (h : d≤n) (q : x≤y) :
    test «rav-zera» (d+x) (n+y) ↔ test «rav-zera» d n ∧ test «rav-zera» x y := by
  simp [test] at * <;> grind

theorem boundary (d n x y : Nat) (h : d≤n) (q : x≤y) (k : ¬test «rav-zera» d n) :
    (n+y)-(d+x)>y-x ∧ ¬test «rav-zera» (d+x) (n+y) := by
  simp [test] at * <;> grind

end Talmud.PressDropObjection
