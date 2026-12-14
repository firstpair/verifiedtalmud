import VerifiedTalmud.Catalog

namespace Talmud.VigilanceGap
open Catalog

/- SOURCE: Pesachim 12b:4–5.
MODELING: Model Abaye’s distinction with uncertainty bounds for witnesses and the public on one clock. A safety margin is adequate when it covers the relevant bound. The larger public error is hypothetical. -/

def testimony (p : Person) (witness : Nat) (margin : Nat) := p=abaye ∧ witness≤margin

def leaven (publicError : Nat) (margin : Nat) := publicError≤margin

theorem excessUncertainty (witness : Nat) (publicError : Nat) (margin : Nat) : testimony abaye witness margin → ¬leaven publicError margin → witness≤margin ∧ margin<publicError ∧ witness<publicError := by
  unfold testimony leaven at *
  grind

theorem necessarySeparation (witness : Nat) (publicError : Nat) : (∃ m : Nat, testimony abaye witness m ∧ ¬leaven publicError m) ↔ witness<publicError := by
  constructor
  · rintro ⟨m,h,k⟩; unfold testimony leaven at *; grind
  · intro h; exact ⟨witness,by unfold testimony leaven; grind⟩

end Talmud.VigilanceGap
