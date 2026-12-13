import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 11a:1. Rabban Gamliel asks for seven, sees eight. The narrator distinguishes Shmuel's words from his invitation status (11a:2).
MODEL: Seven invitations, distinct attendees, all counted once.
-/
namespace Talmud.LoftAttendance
open Catalog

def countFits (v : Person) (absent others : Nat) :=
  v = «rabban-gamliel» ∧ absent ≤ 7 ∧ 7 - absent + others = 8

theorem excess (a x : Nat) (h : countFits «rabban-gamliel» a x) :
    x = a+1 ∧ (x = 1 ↔ a = 0) := by
  simp [countFits] at h
  omega

theorem afterDeparture (a x : Nat) (h : countFits «rabban-gamliel» a x) :
    (7 - a + (x-1) = 7) ∧ (x-1 = 0 ↔ a = 0) := by
  simp [countFits] at h
  omega

end Talmud.LoftAttendance
