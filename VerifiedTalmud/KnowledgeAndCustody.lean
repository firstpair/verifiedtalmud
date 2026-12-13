import VerifiedTalmud.Catalog

namespace Talmud.KnowledgeAndCustody
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:2:1.
MODELING: Anonymous knowledge test and Hanina ben Antigonos’s necessary capacity. Treat an incompatibility as a comparison of principles, not a ruling. -/

def knowledge (knows : Prop) (required : Prop) := (required ↔ knows)

def capacity (p : Person) (guards : Prop) (required : Prop) := p=«rabbi-hanina-b-antigonos» ∧ (¬guards → ¬required)

theorem conflictLocus (knows : Prop) (guards : Prop) (required : Prop) : knowledge knows required → (¬capacity «rabbi-hanina-b-antigonos» guards required ↔ knows ∧ ¬guards) := by
  unfold knowledge capacity at *
  grind

theorem noConverse (knows : Prop) (guards : Prop) : ¬knows → guards → knowledge knows False ∧ capacity «rabbi-hanina-b-antigonos» guards False := by
  unfold knowledge capacity at *
  grind

end Talmud.KnowledgeAndCustody
