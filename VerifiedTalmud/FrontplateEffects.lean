import VerifiedTalmud.Catalog

namespace Talmud.FrontplateEffects
open Catalog

/- SOURCE: Pesachim 78a:5–7.
MODELING: Follow the proposed explanation of the dispute, not a final decision. Piggul means susceptibility and released means leaving the law of misuse. -/

def first (p : Person) (appeases : Prop) (piggul : Prop) (released : Prop) := p=Person.eliezer ∧ appeases ∧ piggul ∧ released

def second (p : Person) (appeases : Prop) (piggul : Prop) (released : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬appeases ∧ ¬piggul ∧ ¬released

theorem correlatedEffects (appeases : Prop) (piggul : Prop) (released : Prop) : first Person.eliezer appeases piggul released ∨ second «rabbi-yose-b-chalafta» appeases piggul released → (piggul ↔ released) := by
  unfold first second at *
  grind

theorem positionRecovered (appeases : Prop) (piggul : Prop) (released : Prop) : piggul ∨ released → first Person.eliezer appeases piggul released ∨ second «rabbi-yose-b-chalafta» appeases piggul released → first Person.eliezer appeases piggul released ∧ ¬second «rabbi-yose-b-chalafta» appeases piggul released := by
  unfold first second at *
  grind

end Talmud.FrontplateEffects
