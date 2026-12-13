import VerifiedTalmud.Catalog

namespace Talmud.WitnessSequence
open Catalog

/- SOURCE: Sotah 47b:6–7.
MODELING: Conflicting testimony only. Compare Hiyya’s simultaneous case with priority for an earlier accepted statement, allowing a pair to outweigh one. No final decision on the objection. -/

def stands (p : Person) (first : Nat) (second : Nat) (opponents : Nat) := p=«rabbi-chiyya» ∧ first<second ∧ opponents=1

theorem successiveSingleton (first : Nat) (second : Nat) (opponents : Nat) : opponents=1 → first≤second → (¬stands «rabbi-chiyya» first second opponents ↔ first=second) := by
  unfold stands at *
  grind

theorem timingNotEnough (first : Nat) (second : Nat) : first<second → stands «rabbi-chiyya» first second 1 ∧ ¬stands «rabbi-chiyya» first second 2 := by
  unfold stands at *
  grind

end Talmud.WitnessSequence
