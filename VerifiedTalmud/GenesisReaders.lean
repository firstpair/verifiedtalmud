import VerifiedTalmud.Catalog

namespace Talmud.GenesisReaders
open Catalog

/- SOURCE: Megillah 22a:2–3.
MODELING: Rava's comparison involves two readers sharing five complete verses. Model a cover without splitting any verse and with a minimum of three per reader. -/

def cover (p : Person) (first : Nat) (second : Nat) (overlap : Nat) := p=rava ∧ 3≤first ∧ 3≤second ∧ first+second=5+overlap

theorem repetitionForced (first : Nat) (second : Nat) (overlap : Nat) : cover rava first second overlap → 0<overlap := by
  unfold cover at *
  grind

theorem minimalRepetition (first : Nat) (second : Nat) (overlap : Nat) : cover rava first second overlap → (overlap=1 ↔ first=3 ∧ second=3) := by
  unfold cover at *
  grind

end Talmud.GenesisReaders
