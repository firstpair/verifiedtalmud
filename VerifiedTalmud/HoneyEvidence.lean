import VerifiedTalmud.Catalog

namespace Talmud.HoneyEvidence
open Catalog

/- SOURCE: Yoma 83b:7–9.
MODELING: Use Abaye’s reading of the Egyptian narrative as temporal evidence only. No treatment recommendation or causal inference is modeled. -/

def orderCase (p : Person) (bread : Nat) (sweet : Nat) (recovery : Nat) := p=abaye ∧ bread<sweet ∧ sweet<recovery

theorem temporalExclusion (bread : Nat) (sweet : Nat) (recovery : Nat) : orderCase abaye bread sweet recovery → bread+2≤recovery ∧ ¬(sweet≤bread) := by
  unfold orderCase at *
  grind

theorem evidencePrecision (bread : Nat) (sweet : Nat) (recovery : Nat) : recovery=bread+2 → (orderCase abaye bread sweet recovery ↔ sweet=bread+1) := by
  unfold orderCase at *
  grind

end Talmud.HoneyEvidence
