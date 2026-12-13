import VerifiedTalmud.Catalog

namespace Talmud.EdibilityOnset
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 1:1:1–2.
MODELING: For a crop eventually edible, index the first edible stage by onset, zero for a crop edible from the start. Ignore other exemptions. Garden seeds never eaten fall outside this domain. -/

def duty (stage : Nat) (onset : Nat) (guarded : Prop) (earth : Prop) := guarded ∧ earth ∧ onset≤stage

theorem delayedObligation (stage : Nat) (onset : Nat) (guarded : Prop) (earth : Prop) : guarded → earth → (¬duty stage onset guarded earth ∧ duty (stage+1) onset guarded earth ↔ onset=stage+1) := by
  unfold duty at *
  grind

theorem sizeIndependence (stage : Nat) (onset : Nat) (guarded : Prop) (earth : Prop) : duty 0 onset guarded earth → duty stage onset guarded earth ∧ onset=0 := by
  unfold duty at *
  grind

end Talmud.EdibilityOnset
