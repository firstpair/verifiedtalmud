import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:10. The corrected chronology makes awareness of doubt precede appointment and certainty follow it.
MODEL: Compare when the case is fixed on each reading. Assume one appointment, doubt no later than certainty and no subsequent removal. Only the strictly straddling example yields the stated opposed verdicts.
-/
namespace Talmud.PreappointmentDoubtTiming
open Catalog

def test (v : Person) (d a c : Nat) := d≤c ∧ (v=«rabbi-shimon-b-lakish» ∧ d<a ∨ v=«rabbi-yochanan-b-napacha» ∧ c<a)

theorem criterion (d a c : Nat) :
    test «rabbi-shimon-b-lakish» d a c ∧ ¬test «rabbi-yochanan-b-napacha» d a c ↔ d<a ∧ a≤c := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d a c : Nat) (h : test «rabbi-shimon-b-lakish» d a c) (q : ¬test «rabbi-yochanan-b-napacha» d a c) :
    test «rabbi-yochanan-b-napacha» d (c+1) c ∧ ¬test «rabbi-shimon-b-lakish» d d c ∧ c-d=(a-d)+(c-a) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PreappointmentDoubtTiming
