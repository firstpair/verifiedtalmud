import VerifiedTalmud.Catalog

namespace Talmud.BurialIntervals
open Catalog

/- SOURCE: Makkot 11b:12.
MODELING: Compare Abaye's post-verdict burial case with the transfer to ancestral graves after the high priest's death. Use half-open intervals in the ordered scenario. -/

def refuge (p : Person) (verdict : Nat) (death : Nat) (priestDeath : Nat) (now : Nat) := p=abaye ∧ verdict<death ∧ death≤now ∧ now<priestDeath

def ancestral (priestDeath : Nat) (now : Nat) := priestDeath≤now

theorem whenTheDestinationChanges (verdict : Nat) (death : Nat) (priestDeath : Nat) (now : Nat) : verdict<death → death≤now → (refuge abaye verdict death priestDeath now ↔ ¬ancestral priestDeath now) := by
  unfold refuge ancestral at *
  grind

theorem firstAncestralTick (verdict : Nat) (death : Nat) (priestDeath : Nat) (now : Nat) : refuge abaye verdict death priestDeath now → ancestral priestDeath (now+1) → priestDeath=now+1 := by
  unfold refuge ancestral at *
  grind

end Talmud.BurialIntervals
