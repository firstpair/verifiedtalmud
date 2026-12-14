import VerifiedTalmud.Catalog

namespace Talmud.TemporaryUtterance
open Catalog

/- SOURCE: Yoma 69b:4–5.
MODELING: Model Dimi’s general restriction on the explicit Name and the response allowing an exceptional occasion. Hold the outside setting fixed in the application. -/

def dimi (p : Person) (outside : Prop) (uttered : Prop) := p=«rav-dimi» ∧ (outside → ¬uttered)

def exception (outside : Prop) (uttered : Prop) (temporary : Prop) := outside → uttered → temporary

theorem requiredQualification (outside : Prop) (uttered : Prop) (temporary : Prop) : ¬dimi «rav-dimi» outside uttered → (exception outside uttered temporary ↔ temporary) := by
  unfold dimi exception at *
  grind

theorem generalizationBlocked (outside : Prop) (uttered : Prop) (temporary : Prop) : exception outside uttered temporary → (¬dimi «rav-dimi» outside uttered ↔ temporary ∧ outside ∧ uttered) := by
  unfold dimi exception at *
  grind

end Talmud.TemporaryUtterance
