import VerifiedTalmud.Catalog

namespace Talmud.SandAsImprovement
open Catalog

/- SOURCE: Shabbat 80b:7.
MODELING: Compare Yehuda's straw and sand verdicts with Rava's explanation that diminished appearance can improve permissibility. Only one additive is considered at a time. -/

def judah (p : Person) (sand : Prop) (straw : Prop) (usable : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (straw → usable) ∧ (sand → ¬usable)

def ravaReading (p : Person) (sand : Prop) (whitens : Prop) (usable : Prop) := p=rava ∧ (sand ∧ ¬whitens → usable)

theorem conflictingEvaluation (sand : Prop) (straw : Prop) (whitens : Prop) (usable : Prop) : sand → ¬whitens → ¬(judah «rabbi-yehudah-b-ilai» sand straw usable ∧ ravaReading rava sand whitens usable) := by
  unfold judah ravaReading at *
  grind

theorem strawWitness (sand : Prop) (straw : Prop) (whitens : Prop) (usable : Prop) : straw → ¬sand → (judah «rabbi-yehudah-b-ilai» sand straw usable ∧ ravaReading rava sand whitens usable ↔ usable) := by
  unfold judah ravaReading at *
  grind

end Talmud.SandAsImprovement
