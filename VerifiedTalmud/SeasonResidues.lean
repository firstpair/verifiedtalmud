import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 56a:10. Samuel's seasons are ninety-one days and seven and a half hours apart. See 56a:8–9 for the listed times.
MODEL: Half-hours from a fixed nominal day boundary. A day has 48 units and the planetary cycle has 14. This checks an ideal calendar, not astronomical observations.
-/
namespace Talmud.SeasonResidues
open Catalog

def time (v : Person) (start quarters : Nat) :=
  if v = «shmuel-(amora)» then start + quarters * (91 * 48 + 15) else start

theorem quarterPhase (s n : Nat) (h : s%12 = 0) :
    time «shmuel-(amora)» s n % 12 = 3 * (n%4) := by
  simp only [time,eq_self,ite_true]
  omega

theorem spring (s y : Nat) (h : s%12 = 0) :
    time «shmuel-(amora)» s (4*y) % 24 = 0 ∨ time «shmuel-(amora)» s (4*y) % 24 = 12 := by
  simp only [time,eq_self,ite_true]
  omega

theorem summer (s y : Nat) (h : s%12 = 0) :
    time «shmuel-(amora)» s (4*y+1) % 24 = 3 ∨ time «shmuel-(amora)» s (4*y+1) % 24 = 15 := by
  simp only [time,eq_self,ite_true]
  omega

theorem autumn (s y : Nat) (h : s%12 = 0) :
    time «shmuel-(amora)» s (4*y+2) % 24 = 6 ∨ time «shmuel-(amora)» s (4*y+2) % 24 = 18 := by
  simp only [time,eq_self,ite_true]
  omega

theorem winter (s y : Nat) (h : s%12 = 0) :
    time «shmuel-(amora)» s (4*y+3) % 24 = 9 ∨ time «shmuel-(amora)» s (4*y+3) % 24 = 21 := by
  simp only [time,eq_self,ite_true]
  omega

theorem planetaryShift (s n : Nat) :
    time «shmuel-(amora)» s (n+1) % 14 = (time «shmuel-(amora)» s n + 1) % 14 := by
  simp only [time,eq_self,ite_true]
  omega

theorem sharedCycle (s n : Nat) :
    (time «shmuel-(amora)» s (n+4*28) % 48 = time «shmuel-(amora)» s n % 48 ∧
     time «shmuel-(amora)» s (n+4*28) % 14 = time «shmuel-(amora)» s n % 14) := by
  simp only [time,eq_self,ite_true]
  omega

end Talmud.SeasonResidues
