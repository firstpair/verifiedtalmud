import VerifiedTalmud.Catalog

namespace Talmud.ThreePrecautions
open Catalog

/- SOURCE: Kiddushin 45a:3–4.
MODELING: Rav’s three precautions after the declaration respond to distinct possible states of paternal consent. Flags express live possibilities rather than simultaneous facts. -/

def threePrecautions (p : Person) (first : Prop) (second : Prop) (neither : Prop) (get : Prop) (release : Prop) (refusal : Prop) := p=rav ∧ ((first → release) ∧ (second → get) ∧ (neither → refusal))

theorem criterion (first : Prop) (second : Prop) (neither : Prop) (get : Prop) (release : Prop) (refusal : Prop) (h : threePrecautions rav first second neither get release refusal) (k : first ∧ second ∧ neither) : release ∧ get ∧ refusal := by
  unfold threePrecautions at *
  grind

theorem consequence (first : Prop) (second : Prop) (neither : Prop) : threePrecautions rav first second neither True True False ↔ ¬neither := by
  unfold threePrecautions at *
  grind

end Talmud.ThreePrecautions
