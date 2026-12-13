import VerifiedTalmud.Catalog

namespace Talmud.BakerReserve
open Catalog

/- SOURCE: Jerusalem Talmud Demai 5:1:1–3.
MODELING: Apply the exclusion reported through Rebbi Shammai to the baker’s calculation. Assume exact division and a reserve distinct from the one-percent portion. -/

def account (p : Person) (batch : Nat) (base : Nat) (reserved : Nat) (portion : Nat) := p=«rebbi-shammai» ∧ batch=base+reserved ∧ base=100*portion

theorem baseCorrection (batch : Nat) (base : Nat) (reserved : Nat) (portion : Nat) : account «rebbi-shammai» batch base reserved portion → (100*portion=batch ↔ reserved=0) := by
  unfold account at *
  grind

theorem feasibleExtraction (batch : Nat) (base : Nat) (reserved : Nat) (portion : Nat) : account «rebbi-shammai» batch base reserved portion → batch-(reserved+portion)=99*portion := by
  unfold account at *
  grind

end Talmud.BakerReserve
