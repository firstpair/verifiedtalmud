import VerifiedTalmud.Catalog

namespace Talmud.WheatDepth
open Catalog
set_option autoImplicit false

def reaches (p : Person) (d s : Nat) := p=«rebbi-hanina-b-yaqqa» ∧ (s≤d ∧ d≤s+50)

theorem layers (d s k : Nat) (x : reaches «rebbi-hanina-b-yaqqa» d s) (y : s≤k) : (reaches «rebbi-hanina-b-yaqqa» d k ↔ k≤d) ∧ d-k≤50 := by
  unfold reaches at *
  grind

theorem overlap (s t : Nat) (x : s≤t) : (reaches «rebbi-hanina-b-yaqqa» t s ↔ t-s≤50) ∧ (reaches «rebbi-hanina-b-yaqqa» (s+50) t ↔ t≤s+50) := by
  unfold reaches at *
  grind

end Talmud.WheatDepth
