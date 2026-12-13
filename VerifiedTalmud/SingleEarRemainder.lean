import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:7:2. Resh Lakish’s one-ear challenge is met with a stalk bearing five ears.
MODEL: In whole ears require harvesting to have begun and at least one ear to remain. This tests feasibility, not a statutory minimum.
-/
namespace Talmud.SingleEarRemainder
open Catalog

def test (v : Person) (n x : Nat) := v=«rabbi-shimon-b-lakish» ∧ (0<x ∧ x<n)

theorem criterion (x : Nat) :
    test «rabbi-shimon-b-lakish» 5 x ∧ ¬test «rabbi-shimon-b-lakish» 1 x ↔ 1≤x ∧ x≤4 := by
  simp [test] at * <;> grind

theorem boundary (n x : Nat) (q : test «rabbi-shimon-b-lakish» n x) :
    2≤n ∧ test «rabbi-shimon-b-lakish» n (n-x) := by
  simp [test] at * <;> grind

end Talmud.SingleEarRemainder
