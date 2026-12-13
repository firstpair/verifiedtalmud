import VerifiedTalmud.Catalog

namespace Talmud.CaravanThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:10:3.
MODELING: Count qualifying travelers toward the three-person minimum. Compare the open alternatives on minors without admitting excluded outsiders. Adult means otherwise qualified. -/

def narrow (adults : Nat) := 3≤adults

def expanded (adults : Nat) (minors : Nat) := 3≤adults+minors

def gross (adults : Nat) (minors : Nat) (outsiders : Nat) := 3≤adults+minors+outsiders

theorem whereMinorsMatter (adults : Nat) (minors : Nat) : ¬(narrow adults ↔ expanded adults minors) ↔ adults<3 ∧ 3-adults≤minors := by
  unfold narrow expanded at *
  grind

theorem misleadingHeadcount (adults : Nat) (minors : Nat) (outsiders : Nat) : gross adults minors outsiders ∧ ¬expanded adults minors ↔ adults+minors<3 ∧ 3-(adults+minors)≤outsiders := by
  unfold expanded gross at *
  grind

end Talmud.CaravanThreshold
