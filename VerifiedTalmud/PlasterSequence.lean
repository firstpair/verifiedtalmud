import VerifiedTalmud.Catalog

namespace Talmud.PlasterSequence
open Catalog

/- SOURCE: Sotah 35b:8–9.
MODELING: Judah’s answer to Shimon distinguishes initial concealment from copying after the plaster came off. Order by successive events. -/

def account (p : Person) (writing : Nat) (cover : Nat) (removeTime : Nat) (copy : Nat) := p=«rabbi-yehudah-b-ilai» ∧ writing<cover ∧ cover<removeTime ∧ removeTime<copy

theorem interveningActs (writing : Nat) (cover : Nat) (removeTime : Nat) (copy : Nat) : account «rabbi-yehudah-b-ilai» writing cover removeTime copy → writing+3≤copy := by
  unfold account at *
  grind

theorem earliestAccess (writing : Nat) (cover : Nat) (removeTime : Nat) (copy : Nat) : account «rabbi-yehudah-b-ilai» writing cover removeTime copy → copy=writing+3 → cover=writing+1 ∧ removeTime=writing+2 := by
  unfold account at *
  grind

end Talmud.PlasterSequence
