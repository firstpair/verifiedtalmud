import VerifiedTalmud.Catalog

namespace Talmud.PassingCompromise
open Catalog

/- SOURCE: Sanhedrin 32b:5–6.
MODELING: Rav Ashi’s compromise reading illustrated by the narrow passage. Equal positive occupancy intervals, permitted to touch endpoints. -/

def safe (p : Person) (first : Nat) (second : Nat) (duration : Nat) := p=«rav-ashi» ∧ (first+duration≤second ∨ second+duration≤first)

theorem firstPriority (first : Nat) (second : Nat) (duration : Nat) : first≤second → (safe «rav-ashi» first second duration ↔ duration≤second-first) := by
  unfold safe at *
  grind

theorem forcedSequencing (first : Nat) (duration : Nat) : 0<duration → ¬safe «rav-ashi» first first duration ∧ safe «rav-ashi» first (first+duration) duration := by
  unfold safe at *
  grind

end Talmud.PassingCompromise
