import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 8:6:8. A reduced original claim of a mina on two hundred is distinguished from acknowledging partial payment.
MODEL: Model a mina as one hundred. Compare fixed balance after a transfer with the same amount claimed by reduction.
-/
namespace Talmud.ReducedMarriageClaim
open Catalog

def test (face paid balance : Nat) := paid+balance=face

theorem criterion (f p b : Nat) (h : test f p b) :
    b<f ↔ 0<p := by
  simp [test] at * <;> grind

theorem boundary (p : Nat) :
    test 200 p 100 ↔ p=100 ∧ test 100 0 100 := by
  simp [test] at * <;> grind

end Talmud.ReducedMarriageClaim
