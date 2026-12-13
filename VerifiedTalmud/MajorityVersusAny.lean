import VerifiedTalmud.Catalog

namespace Talmud.MajorityVersusAny
open Catalog

/- SOURCE: Chullin 45b:5.
MODELING: Compare only the two abstract quantitative thresholds for the case named in the text. Measure in equal discrete units and interpret majority strictly. -/

def anySize (p : Person) (part : Nat) := p=rav ∧ 0<part

def most (p : Person) (size : Nat) (part : Nat) := p=«shmuel-(amora)» ∧ size<2*part

theorem entireDisputeBand (size : Nat) (part : Nat) : anySize rav part ∧ ¬most «shmuel-(amora)» size part ↔ 1≤part ∧ 2*part≤size := by
  unfold anySize most at *
  grind

theorem firstMajority (size : Nat) (part : Nat) : most «shmuel-(amora)» size part → ¬most «shmuel-(amora)» size (part-1) → 2*part=size+1 ∨ 2*part=size+2 := by
  unfold most at *
  grind

end Talmud.MajorityVersusAny
