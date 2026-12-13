import VerifiedTalmud.Catalog

namespace Talmud.AddedWitness
open Catalog

/- SOURCE: Makkot 5b:23–25.
MODELING: Rabbi Akiva's third witness receives the status of the original witnesses. Compare the following disqualification of the entire group with simply counting valid survivors. Assume one joined group. -/

def grouping (p : Person) (original : Nat) (extra : Nat) (invalidCount : Nat) (remaining : Nat) := p=Person.akiva ∧ original=2 ∧ 1≤extra ∧ original+extra=invalidCount+remaining

def survivors (remaining : Nat) := 2≤remaining

theorem unimpairedQuorum (original : Nat) (extra : Nat) (invalidCount : Nat) (remaining : Nat) : grouping Person.akiva original extra invalidCount remaining → invalidCount=1 → survivors remaining ∧ 0<invalidCount := by
  unfold grouping survivors at *
  grind

theorem scopeOfNumericalTest (original : Nat) (extra : Nat) (invalidCount : Nat) (remaining : Nat) : grouping Person.akiva original extra invalidCount remaining → (survivors remaining ↔ invalidCount≤extra) := by
  unfold grouping survivors at *
  grind

end Talmud.AddedWitness
