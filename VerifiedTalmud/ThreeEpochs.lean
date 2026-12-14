import VerifiedTalmud.Catalog

namespace Talmud.ThreeEpochs
open Catalog

/- SOURCE: Sanhedrin 97a:14.
MODELING: Use a zero-based elapsed-year index for the three equal blocks in the school's teaching. No date or independent chronology is claimed. -/

def middle (year : Nat) := 2000≤year ∧ year<4000

def lastEra (year : Nat) := 4000≤year ∧ year<6000

theorem translation (year : Nat) : middle year ↔ lastEra (year+2000) := by
  unfold middle lastEra at *
  grind

theorem twoShifts (year : Nat) : lastEra (year+4000) ↔ year<2000 := by
  unfold lastEra at *
  grind

end Talmud.ThreeEpochs
