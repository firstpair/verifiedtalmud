import VerifiedTalmud.Catalog

namespace Talmud.EquinoxMargins
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:1:17.
MODELING: Model the objection of Yose bar Abun assuming equal core durations, adding both transitional periods to night. No physical measurements. -/

def claim (p : Person) (core : Nat) (morning : Nat) (evening : Nat) (night : Nat) (day : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ night=core+morning+evening ∧ day=core

theorem equalityObstruction (core : Nat) (morning : Nat) (evening : Nat) (night : Nat) (day : Nat) : claim «rebbi-yose-b-rebbu-abun» core morning evening night day → (night=day ↔ morning=0 ∧ evening=0) := by
  unfold claim at *
  grind

theorem reallocation (core : Nat) (morning : Nat) (evening : Nat) (night : Nat) (day : Nat) : claim «rebbi-yose-b-rebbu-abun» core morning evening night day → (night-morning=day+morning ↔ morning=evening) := by
  unfold claim at *
  grind

end Talmud.EquinoxMargins
