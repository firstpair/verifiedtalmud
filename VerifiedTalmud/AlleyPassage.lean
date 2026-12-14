import VerifiedTalmud.Catalog

namespace Talmud.AlleyPassage
open Catalog

/- SOURCE: Eruvin 73b:11–14.
MODELING: Use Yosef's explanation of Rav's wording. Treat passage through the alley entrances as necessary for the merger, even in the examples from partnership. -/

def requirement (p : Person) (valid : Prop) (outward : Prop) (inward : Prop) := p=rav ∧ (valid → outward ∧ inward)

theorem bothWays (valid : Prop) (outward : Prop) (inward : Prop) : requirement rav valid outward inward → ¬(outward ↔ inward) → ¬valid := by
  unfold requirement at *
  grind

theorem replyToTheObjections (valid : Prop) (outward : Prop) (inward : Prop) : valid → (requirement rav valid outward inward ↔ outward ∧ inward) := by
  unfold requirement at *
  grind

end Talmud.AlleyPassage
