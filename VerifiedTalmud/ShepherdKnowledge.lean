import VerifiedTalmud.Catalog

namespace Talmud.ShepherdKnowledge
open Catalog

/- SOURCE: Temurah 22b:7.
MODELING: Each knowledge indicator means the party knows the animal’s whereabouts. Pappa excludes the cases of known location for either custodian. Assume total ignorance counts as loss. The distant observer question is unresolved. -/

def constraints (p : Person) (owner : Prop) (shepherd : Prop) (distant : Prop) (lost : Prop) := p=«rav-pappa» ∧ ((owner ∨ shepherd) → ¬lost) ∧ ((¬owner ∧ ¬shepherd ∧ ¬distant) → lost)

theorem necessaryIgnorance (owner : Prop) (shepherd : Prop) (distant : Prop) (lost : Prop) : constraints «rav-pappa» owner shepherd distant lost → lost → ¬owner ∧ ¬shepherd := by
  unfold constraints at *
  grind

theorem distantObserver (owner : Prop) (shepherd : Prop) (distant : Prop) : distant → ¬owner → ¬shepherd → constraints «rav-pappa» owner shepherd distant True ∧ constraints «rav-pappa» owner shepherd distant False := by
  unfold constraints at *
  grind

end Talmud.ShepherdKnowledge
