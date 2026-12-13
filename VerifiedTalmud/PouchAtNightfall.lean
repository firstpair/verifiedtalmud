import VerifiedTalmud.Catalog

namespace Talmud.PouchAtNightfall
open Catalog

/- SOURCE: Shabbat 153a:11–12.
MODELING: Restrict attention to the two routes listed for the purse, with an animal available for the fallback. Treat priority as a choice of route rather than a general prohibition. -/

def route (companion : Prop) (animal : Prop) (handOver : Prop) (load : Prop) := (handOver ↔ companion) ∧ (load ↔ animal ∧ ¬companion)

theorem exclusivityAndCoverage (companion : Prop) (animal : Prop) (handOver : Prop) (load : Prop) : route companion animal handOver load → ¬(handOver ∧ load) ∧ (handOver ∨ load ↔ companion ∨ animal) := by
  unfold route at *
  grind

theorem forcedFallback (companion : Prop) (animal : Prop) (handOver : Prop) (load : Prop) : route companion animal handOver load → animal → (load ↔ ¬handOver) ∧ (¬load ↔ companion) := by
  unfold route at *
  grind

end Talmud.PouchAtNightfall
