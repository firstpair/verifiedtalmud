import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 98b:1-5. Rabbi Yehuda’s actual rest test is compared with the proposed three-handbreadth rule.
MODEL: Assume a vertical wall. Use subdivisions with h units per handbreadth and d clearance. Exclude zero unit scales.
-/
namespace Talmud.ScrollRestBoundary
open Catalog

def test (v : Person) (s : Prop) (d h : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (0<h ∧ (s ∧ 0<d ∨ ¬s ∧ 3*h≤d))

theorem criterion (d h : Nat) :
    test «rabbi-yehudah-b-ilai» True d h ∧ ¬test «rabbi-yehudah-b-ilai» False d h ↔ 0<d ∧ d<3*h := by
  simp [test] at * <;> grind

theorem boundary (d h x : Nat) (q : test «rabbi-yehudah-b-ilai» True d h) :
    test «rabbi-yehudah-b-ilai» False (d+x) h ↔ 3*h-d≤x := by
  simp [test] at * <;> grind

end Talmud.ScrollRestBoundary
