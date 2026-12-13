import VerifiedTalmud.Catalog

namespace Talmud.TiberiasVenues
open Catalog

/- SOURCE: Berakhot 8a:20.
MODELING: Ammi’s and Assi’s shared practice. Suppose at most one of the thirteen synagogues coincides with the study site, without presuming whether it was a synagogue. -/

def practice (p : Person) (synagogues : Nat) (eligible : Nat) (excluded : Nat) := (p=«rabbi-ammi» ∨ p=«rabbi-assi») ∧ synagogues=13 ∧ eligible≤1 ∧ excluded+eligible=synagogues

theorem lowerBound (synagogues : Nat) (eligible : Nat) (excluded : Nat) : practice «rabbi-ammi» synagogues eligible excluded → excluded≥12 := by
  unfold practice at *
  grind

theorem recoverOverlap (synagogues : Nat) (eligible : Nat) (excluded : Nat) : practice «rabbi-assi» synagogues eligible excluded → (excluded=12 ↔ eligible=1) := by
  unfold practice at *
  grind

end Talmud.TiberiasVenues
