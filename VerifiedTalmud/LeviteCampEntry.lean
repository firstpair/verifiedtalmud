import VerifiedTalmud.Catalog

namespace Talmud.LeviteCampEntry
open Catalog

/- SOURCE: Nazir 45a:1–2.
MODELING: Model the baraita's reading of Moses bringing Joseph's remains into his camp. Gate means that the same admission applies to the location identified in the question. -/

def precedent (p : Person) (sameCamp : Prop) (admitted : Prop) := p=«moses» ∧ sameCamp ∧ admitted

def extension (sameCamp : Prop) (admitted : Prop) (gate : Prop) := sameCamp ∧ admitted → gate

theorem localConsequence (sameCamp : Prop) (admitted : Prop) (gate : Prop) : precedent «moses» sameCamp admitted → extension sameCamp admitted gate → gate := by
  unfold precedent extension at *
  grind

theorem whereAnExceptionMustAct (sameCamp : Prop) (admitted : Prop) (gate : Prop) : precedent «moses» sameCamp admitted → ¬gate → ∀ c : Prop, ((sameCamp ∧ admitted ∧ c → gate) ↔ ¬c) := by
  unfold precedent at *
  grind

end Talmud.LeviteCampEntry
