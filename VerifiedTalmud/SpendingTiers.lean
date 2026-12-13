import VerifiedTalmud.Catalog

namespace Talmud.SpendingTiers
open Catalog

/- SOURCE: Chullin 84a:21.
MODELING: Use the one, ten, fifty and hundred maneh examples in Eleazar ben Azaria's teaching. Compare the last tier's daily pot with the weekly rhythm of the earlier tiers, holding cost per pot fixed over a seven-day week. -/

def weekly (p : Person) (means : Nat) (cost : Nat) (outlay : Nat) := p=«rabbi-elazar-b-azaryah» ∧ (means=1 ∨ means=10 ∨ means=50) ∧ outlay=cost

def daily (p : Person) (means : Nat) (cost : Nat) (outlay : Nat) := p=«rabbi-elazar-b-azaryah» ∧ means=100 ∧ outlay=7*cost

theorem identifyingTheSchedule (means : Nat) (cost : Nat) (outlay : Nat) : 0<cost → (weekly «rabbi-elazar-b-azaryah» means cost outlay ∨ daily «rabbi-elazar-b-azaryah» means cost outlay) → (cost<outlay ↔ means=100) := by
  unfold weekly daily at *
  grind

theorem changeOfScale (first : Nat) (second means cost : Nat) : weekly «rabbi-elazar-b-azaryah» means cost first → daily «rabbi-elazar-b-azaryah» (2*means) cost second → 0<cost → means=50 ∧ 2*first<second := by
  unfold weekly daily at *
  grind

end Talmud.SpendingTiers
