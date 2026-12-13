import VerifiedTalmud.Catalog

namespace Talmud.PsalmVisions
open Catalog

/- SOURCE: Gittin 57b:11.
MODELING: Rav’s reading of the two passages as evidence for David’s two visions. Each premise denotes acceptance of the corresponding allusion. -/

def gloss (p : Person) (babylon : Prop) (edom : Prop) (first : Prop) (second : Prop) := p=rav ∧ (babylon → first) ∧ (edom → second)

def both (p : Person) (first : Prop) (second : Prop) := p=«king-david» ∧ first ∧ second

theorem dualInference (babylon : Prop) (edom : Prop) (first : Prop) (second : Prop) : gloss rav babylon edom first second → babylon → edom → both «king-david» first second := by
  unfold gloss both at *
  grind

theorem missingSupport (babylon : Prop) (edom : Prop) (first : Prop) (second : Prop) : gloss rav babylon edom first second → babylon → ¬both «king-david» first second → ¬edom ∧ ¬second := by
  unfold gloss both at *
  grind

end Talmud.PsalmVisions
