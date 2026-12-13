import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:1:1. The Mishnah gives distinct stages for casual eating and early separation of hallah.
MODEL: Let f mark the grain-specific finishing stage and a added water. In quarter units n, test eligibility to separate when s is true and permission for casual eating otherwise.
-/
namespace Talmud.DoughSnackAndLifting
open Catalog

def test (s a f : Prop) (n : Nat) := (s ∧ a ∧ 5≤n) ∨ (¬s ∧ ¬f)

theorem criterion (a f : Prop) (n : Nat) :
    test True a f n ∧ test False a f n ↔ a ∧ ¬f ∧ 5≤n := by
  simp [test] at * <;> grind

theorem boundary (a f : Prop) (n k : Nat) (h : test True a f (n+k)) :
    (test True a f n ↔ 5≤n) ∧ (test False a f n ↔ test False a f (n+k)) := by
  simp [test] at * <;> grind

end Talmud.DoughSnackAndLifting
