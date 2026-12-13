import VerifiedTalmud.Catalog

namespace Talmud.ConversionChoice
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:2:4.
MODELING: In the two existing unions case model the choice when neither was recognized and the restriction after recognizing one. Leave recognition of both open. -/

def choice (first : Prop) (second : Prop) (keepFirst : Prop) := (first ∧ ¬second → keepFirst) ∧ (second ∧ ¬first → ¬keepFirst)

theorem alternativeAvailable (first : Prop) (second : Prop) : ¬(first ∧ second) → (choice first second True ∧ choice first second False ↔ ¬first ∧ ¬second) := by
  unfold choice at *
  grind

theorem uniqueSelection (first : Prop) (second : Prop) (keepFirst : Prop) : first ∨ second → ¬(first ∧ second) → (choice first second keepFirst ↔ (keepFirst ↔ first)) := by
  unfold choice at *
  grind

end Talmud.ConversionChoice
