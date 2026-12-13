import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:8:5. The appointment example of Joshua ben Levi supports requiring full competence even for a limited remit.
MODEL: Represent competence by number of mastered domains in a fixed inventory. A nonempty remit cannot exceed it.
-/
namespace Talmud.LimitedAppointment
open Catalog

def test (v : Person) (mastered total requested : Nat) := v=«rabbi-yehoshua-b-levi» ∧ mastered=total ∧ requested>0 ∧ requested≤total

theorem criterion (m t : Nat) :
    (∃ r, test «rabbi-yehoshua-b-levi» m t r) ↔ m=t ∧ t>0 := by
  constructor
  · rintro ⟨r,h⟩
    simp [test] at * <;> omega
  · intro h
    exact ⟨t,rfl,by omega⟩

theorem boundary (m t r : Nat) (h : test «rabbi-yehoshua-b-levi» m t r) :
    test «rabbi-yehoshua-b-levi» m t 1 ∧ ¬test «rabbi-yehoshua-b-levi» m (t+1) r := by
  simp [test] at * <;> grind

end Talmud.LimitedAppointment
