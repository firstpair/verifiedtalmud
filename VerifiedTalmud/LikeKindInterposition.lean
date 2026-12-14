import VerifiedTalmud.Catalog

namespace Talmud.LikeKindInterposition
open Catalog

/- SOURCE: Bekhorot 9b:1–2.
MODELING: Compare physical interposition with the operative barrier in Rav's like-kind response. Assume other barriers absent. -/

def physical (between : Prop) (blocked : Prop) := between → blocked

def qualified (p : Person) (same : Prop) (between : Prop) (blocked : Prop) := p=rav ∧ (blocked ↔ between ∧ ¬same)

theorem failedInference (same : Prop) (between : Prop) (blocked : Prop) : qualified rav same between blocked → (¬physical between blocked ↔ between ∧ same) := by
  unfold physical qualified at *
  grind

theorem diagnosticCapacity (same : Prop) (between : Prop) (blocked : Prop) : qualified rav same between blocked → ¬blocked → (between → same) ∧ qualified rav False False False := by
  unfold qualified at *
  grind

end Talmud.LikeKindInterposition
