import VerifiedTalmud.Catalog

namespace Talmud.DespairAndReleaseWriting
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:4:3.
MODELING: Distinguish loss of permission to demand service from the document requirement in the reported teaching and Johanan's analogy. Test the two consequences after despair without a converse. -/

def limit (p : Person) (despair : Prop) (serviceAllowed : Prop) := p=rabi ∧ (despair → ¬serviceAllowed)

def writing (p : Person) (despair : Prop) (needsDocument : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (despair → needsDocument)

theorem distinctEffects (despair : Prop) (serviceAllowed : Prop) (needsDocument : Prop) : despair → (limit rabi despair serviceAllowed ∧ writing «rabbi-yochanan-b-napacha» despair needsDocument ↔ ¬serviceAllowed ∧ needsDocument) := by
  unfold limit writing at *
  grind

theorem erroneousEquivalence (despair : Prop) (serviceAllowed : Prop) (needsDocument : Prop) : limit rabi despair serviceAllowed → writing «rabbi-yochanan-b-napacha» despair needsDocument → (serviceAllowed ↔ needsDocument) → ¬despair := by
  unfold limit writing at *
  grind

end Talmud.DespairAndReleaseWriting
