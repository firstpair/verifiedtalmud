import VerifiedTalmud.Catalog

namespace Talmud.HeraldMeaning
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 5:1:15.
MODELING: Rav challenges a uniform avian interpretation by citing Ben Gever. Test lexical uniformity explicitly without assuming that every use must agree. -/

def reply (p : Person) (nameBird : Prop) := p=rav ∧ ¬nameBird

def premise (nameBird : Prop) (callBird : Prop) (uniform : Prop) := uniform → (nameBird ↔ callBird)

theorem whenDecisive (nameBird : Prop) (callBird : Prop) (uniform : Prop) : reply rav nameBird → premise nameBird callBird uniform → uniform → ¬callBird := by
  unfold reply premise at *
  grind

theorem homonymyEscape (nameBird : Prop) (callBird : Prop) (uniform : Prop) : reply rav nameBird → callBird → (premise nameBird callBird uniform ↔ ¬uniform) := by
  unfold reply premise at *
  grind

end Talmud.HeraldMeaning
