import VerifiedTalmud.Catalog

namespace Talmud.ContinuingAtonement
open Catalog

/- SOURCE: Sanhedrin 82b:6.
MODELING: Read the continuing atonement associated with the covenant of peace as suitability at every time from its onset. Test finite expiry as a competing temporal claim, without asserting a historical outcome. -/

def continuing (p : Person) (onset : Nat) (horizon : Nat) := p=«pinchas» ∧ onset≤horizon

def finite (onset : Nat) (horizon : Nat) (expiry : Nat) := onset≤horizon ∧ horizon<expiry

theorem noFinalHorizon (onset : Nat) (expiry : Nat) : ∃ t : Nat, continuing «pinchas» onset t ∧ ¬finite onset t expiry := by
  unfold continuing finite
  exact ⟨onset+expiry,by grind⟩

theorem indistinguishableEarlyHorizons (onset : Nat) (horizon : Nat) (expiry : Nat) : continuing «pinchas» onset horizon → ((∀ t : Nat, onset≤t → t≤horizon → finite onset t expiry) ↔ horizon<expiry) := by
  unfold continuing finite
  intro h
  constructor
  · intro a
    have := a horizon (by grind) (by grind)
    grind
  · grind

end Talmud.ContinuingAtonement
