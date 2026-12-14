import VerifiedTalmud.Catalog

namespace Talmud.GarmentProof
open Catalog

/- SOURCE: Chullin 35a:7–8.
MODELING: Garment means a stricter comparison applies in the garment case. Food denotes the analogous conclusion in the other domain. Model Rava's objection as a challenge to transfer. -/

def objection (p : Person) (same : Prop) := p=rava ∧ ¬same

def inference (garment : Prop) (food : Prop) (same : Prop) := same → garment → food

theorem countermodel (garment : Prop) (food : Prop) (same : Prop) : garment → ¬food → (inference garment food same ↔ objection rava same) := by
  unfold objection inference at *
  grind

theorem neitherOutcomeForced (garment : Prop) (same : Prop) : objection rava same → ∀ b : Prop, inference garment b same := by
  unfold objection inference at *
  grind

end Talmud.GarmentProof
