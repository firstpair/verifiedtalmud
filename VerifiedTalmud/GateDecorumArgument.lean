import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:5:13. Rabbi Yose ben Yehuda reasons from decorum at a king’s gate to the Temple Mount.
MODEL: Represent minimum standards by ranks with the divine gate at least as demanding as the royal one. Assume the same scale can compare a garment’s acceptability at either gate.
-/
namespace Talmud.GateDecorumArgument
open Catalog

def test (v : Person) (k d x : Nat) := v=«rabbi-yose-b-yehudah» ∧ (k≤d ∧ d≤x)

theorem criterion (k d x : Nat) (h : k≤d) :
    ¬test «rabbi-yose-b-yehudah» k d x ∧ k≤x ↔ k≤x ∧ x<d := by
  simp [test] at * <;> grind

theorem boundary (k d x n : Nat) (h : k≤d) (q : x<k) :
    ¬test «rabbi-yose-b-yehudah» k d x ∧ (test «rabbi-yose-b-yehudah» k d (x+n) ↔ d-x≤n) := by
  simp [test] at * <;> omega

end Talmud.GateDecorumArgument
