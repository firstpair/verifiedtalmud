import VerifiedTalmud.Catalog

namespace Talmud.AmbiguousDedication
open Catalog

/- SOURCE: Nedarim 6a:2–4.
MODELING: Abaye’s proposed response treats the personal phrase as restricting application to the speaker, while the omitted phrase might signal general dedication. Test this response conditionally. -/

def ambiguousDedication (p : Person) (speaker : Prop) (personal : Prop) (general : Prop) := p=abaye ∧ (speaker ∨ (¬personal ∧ general))

theorem criterion (speaker : Prop) (general : Prop) : ambiguousDedication abaye speaker False general ∧ ¬ambiguousDedication abaye speaker True general ↔ ¬speaker ∧ general := by
  unfold ambiguousDedication at *
  grind

theorem consequence (personal : Prop) (general : Prop) : ambiguousDedication abaye True personal general ∧ ambiguousDedication abaye True False general := by
  unfold ambiguousDedication at *
  grind

end Talmud.AmbiguousDedication
