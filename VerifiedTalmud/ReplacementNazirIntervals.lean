import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 8:1:1. Rabbi Yehoshua has the volunteer begin immediately if the survivor was impure and thirty days later otherwise.
MODEL: Use elapsed days starting at zero and half-open intervals of thirty days for the volunteer alone. This proposal depends on finding a volunteer.
-/
namespace Talmud.ReplacementNazirIntervals
open Catalog

def test (v : Person) (impure : Prop) (day : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ ((impure ∧ day<30) ∨ (¬impure ∧ 30≤day ∧ day<60))

theorem criterion (d : Nat) :
    (test «rabbi-yehoshua-b-hananyah» True d ∨ test «rabbi-yehoshua-b-hananyah» False d) ↔ d<60 := by
  simp [test] at * <;> grind

theorem boundary (d : Nat) (h : d<30) (i : Prop) :
    test «rabbi-yehoshua-b-hananyah» i d ↔ ¬test «rabbi-yehoshua-b-hananyah» i (d+30) := by
  simp [test] at * <;> grind

end Talmud.ReplacementNazirIntervals
