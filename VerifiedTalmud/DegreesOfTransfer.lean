import VerifiedTalmud.Catalog

namespace Talmud.DegreesOfTransfer
open Catalog

/- SOURCE: Chagigah 24a:8.
MODELING: In the dry-hand dispute for sacred food distinguish invalidation alone from the capacity to transmit impurity further. Model the stronger result as including the weaker effect. -/

def full (p : Person) (invalid : Prop) (further : Prop) := p=rabi ∧ invalid ∧ further

def limited (p : Person) (invalid : Prop) (further : Prop) := p=«rabbi-yose-b-yehudah» ∧ invalid ∧ ¬further

theorem observationInsufficient (invalid : Prop) (further : Prop) : full rabi invalid further ∨ limited «rabbi-yose-b-yehudah» invalid further ↔ invalid := by
  unfold full limited at *
  grind

theorem discriminatingEvidence (invalid : Prop) (further : Prop) : full rabi invalid further ∨ limited «rabbi-yose-b-yehudah» invalid further → (full rabi invalid further ↔ further) ∧ (limited «rabbi-yose-b-yehudah» invalid further ↔ ¬further) := by
  unfold full limited at *
  grind

end Talmud.DegreesOfTransfer
