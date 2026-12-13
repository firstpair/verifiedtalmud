import VerifiedTalmud.Catalog

namespace Talmud.EighthDayFruit
open Catalog

/- SOURCE: Sukkah 46b:8.
MODELING: Compare Levi's extension with the father of Shmuel's initial stopping point. Restrict to the seven festival days and their eighth. No extension inferred beyond that range. -/

def longer (p : Person) (day : Nat) := p=«levi-b-sisi» ∧ 1≤day ∧ day≤8

def original (day : Nat) := 1≤day ∧ day≤7

theorem exactExtension (day : Nat) : ¬(longer «levi-b-sisi» day ↔ original day) ↔ day=8 := by
  unfold longer original at *
  grind

theorem successiveObservations (day : Nat) : original day ∧ longer «levi-b-sisi» (day+1) ∧ ¬original (day+1) ↔ day=7 := by
  unfold longer original at *
  grind

end Talmud.EighthDayFruit
