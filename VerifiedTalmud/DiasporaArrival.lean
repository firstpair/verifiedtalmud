import VerifiedTalmud.Catalog

namespace Talmud.DiasporaArrival
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:12.
MODELING: Use a timeline in which the delegation departed, reached the Euphrates, and then arrived. Consider only this reason for intercalation and the restriction reported by Rabbi Shmuel bar Nahman. -/

def traveling (start : Nat) (arrival : Nat) (decision : Nat) := start≤decision ∧ decision<arrival

def qualified (p : Person) (start : Nat) (river : Nat) (arrival : Nat) (decision : Nat) := p=«rabbi-shmuel-b-nahmani» ∧ start≤decision ∧ decision<arrival ∧ river≤decision

theorem excludedTravelers (start : Nat) (river : Nat) (arrival : Nat) (decision : Nat) : start≤river → river≤arrival → (traveling start arrival decision ∧ ¬qualified «rabbi-shmuel-b-nahmani» start river arrival decision ↔ start≤decision ∧ decision<river) := by
  unfold traveling qualified at *
  grind

theorem nonemptyOpportunity (start : Nat) (river : Nat) (arrival : Nat) : start≤river → ((∃ d : Nat, qualified «rabbi-shmuel-b-nahmani» start river arrival d) ↔ river<arrival) := by
  unfold qualified
  intro h
  constructor
  · grind
  · intro e
    exact ⟨river,by grind⟩

end Talmud.DiasporaArrival
