import VerifiedTalmud.Catalog

namespace Talmud.MemorialWeek
open Catalog
set_option autoImplicit false

def duration (p : Person) (after : Bool) :=
  if p = «rabban-yochanan-b-zakkai» ∧ after then 7 else 1

def includesDay (start length day : Nat) :=
  ∃ i, i < length ∧ (start+i)%7 = day

theorem full_rotation (start d : Nat) (hd : d < 7) :
    includesDay start (duration «rabban-yochanan-b-zakkai» true) d := by
  simp [includesDay,duration]
  by_cases h : start%7 ≤ d
  · exact ⟨d-start%7,by omega,by omega⟩
  · exact ⟨d+7-start%7,by omega,by omega⟩

theorem first_separated (start d : Nat) (h : d < 7) :
    (includesDay start (duration «rabban-yochanan-b-zakkai» true) d ∧
    ¬includesDay start (duration «rabban-yochanan-b-zakkai» false) d) ↔
    start%7 ≠ d := by
  rw [and_iff_right (full_rotation start d h)]
  simp [duration,includesDay]

end Talmud.MemorialWeek
