import VerifiedTalmud.Catalog

namespace Talmud.VesselEstimate
open Catalog

/- SOURCE: Chullin 97b:7.
MODELING: Combine broth, solids and pieces in the base. Compare the two versions of Hanina's pot term at an arbitrary fixed threshold. -/

def whole (food : Nat) (pot : Nat) (target : Nat) := target≤food+pot

def content (food : Nat) (absorbed : Nat) (target : Nat) := target≤food+absorbed

theorem extraRange (food : Nat) (pot : Nat) (absorbed : Nat) (target : Nat) : whole food pot target ∧ ¬content food absorbed target ↔ food+absorbed<target ∧ target≤food+pot := by
  unfold whole content at *
  grind

theorem noReversal (food : Nat) (pot : Nat) (absorbed : Nat) (target : Nat) : absorbed≤pot → content food absorbed target → whole food pot target := by
  unfold whole content at *
  grind

end Talmud.VesselEstimate
