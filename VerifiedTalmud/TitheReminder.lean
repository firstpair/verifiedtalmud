import VerifiedTalmud.Catalog

namespace Talmud.TitheReminder
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 7:8:1–2.
MODELING: Abbahu explains two tithe readings as reminders at the transition from seventh to eighth year. Compare recurrence in whole seven-year cycles, assuming a fixed phase and no missing observances. -/

def reminders (p : Person) (cycles : Nat) := if p=«rabbi-abahu» then 2*cycles else 0

theorem join (m n : Nat) : reminders «rabbi-abahu» (m+n)=reminders «rabbi-abahu» m+reminders «rabbi-abahu» n := by
  simp [reminders,Nat.mul_add]

theorem odd (m n : Nat) : reminders «rabbi-abahu» m≠2*n+1 := by
  simp [reminders]; omega

end Talmud.TitheReminder
