import VerifiedTalmud.Catalog

namespace Talmud.RecoveryRanks
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:4:7.
MODELING: Use smaller ordinals for earlier recovery with a qualifying Mishnah teacher. Equal means the father equals the teacher in standing. -/

def order (own : Nat) (father : Nat) (tutor : Nat) (equal : Prop) := own<father ∧ own<tutor ∧ (equal ∧ father<tutor ∨ ¬equal ∧ tutor<father)

theorem requiredSpread (own : Nat) (father : Nat) (tutor : Nat) (equal : Prop) : order own father tutor equal → own+2≤max father tutor := by
  unfold order at *
  grind

theorem recoveringStanding (own : Nat) (father : Nat) (tutor : Nat) (equal : Prop) : order own father tutor equal → (equal ↔ tutor≥father) := by
  unfold order at *
  grind

end Talmud.RecoveryRanks
