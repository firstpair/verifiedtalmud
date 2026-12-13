import VerifiedTalmud.Catalog

namespace Talmud.RepeatedPairing
open Catalog

/- SOURCE: Chullin 140a:11.
MODELING: Rava’s proposed exclusion concerns repeated pairing prior to release. Test the timing objection only, not permission for later use. -/

def repeatedPairing (p : Person) (pairAt : Nat) (release : Nat) := p=rava ∧ (pairAt<release)

theorem criterion (pairAt : Nat) (release : Nat) (h : repeatedPairing rava pairAt release) (k : Nat) : ¬repeatedPairing rava (pairAt+k) release ↔ release-pairAt≤k := by
  unfold repeatedPairing at *
  grind

theorem consequence (pairAt : Nat) (release : Nat) (b : Nat) : repeatedPairing rava (min pairAt b) release ↔ repeatedPairing rava pairAt release ∨ repeatedPairing rava b release := by
  unfold repeatedPairing at *
  grind

end Talmud.RepeatedPairing
