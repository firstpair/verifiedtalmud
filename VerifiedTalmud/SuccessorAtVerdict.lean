import VerifiedTalmud.Catalog

namespace Talmud.SuccessorAtVerdict
open Catalog

/- SOURCE: Makkot 11b:6.
MODELING: Use the Mishnah's successive officeholders. Distinguish a verdict after the first death with no incumbent from one during the successor's tenure. Exclude simultaneous events. -/

def successor (firstDeath : Nat) (appointment : Nat) (verdict : Nat) (secondDeath : Nat) := firstDeath<appointment ∧ appointment<verdict ∧ verdict<secondDeath

def vacant (firstDeath : Nat) (appointment : Nat) (verdict : Nat) := firstDeath<verdict ∧ verdict<appointment

theorem partitionOfTheInterval (firstDeath : Nat) (appointment : Nat) (verdict : Nat) (secondDeath : Nat) : firstDeath<appointment → firstDeath<verdict → verdict<secondDeath → (successor firstDeath appointment verdict secondDeath ∨ vacant firstDeath appointment verdict ↔ verdict≠appointment) := by
  unfold successor vacant at *
  grind

theorem minimumInterval (firstDeath : Nat) (appointment : Nat) (verdict : Nat) (secondDeath : Nat) : successor firstDeath appointment verdict secondDeath → firstDeath+3≤secondDeath := by
  unfold successor at *
  grind

end Talmud.SuccessorAtVerdict
