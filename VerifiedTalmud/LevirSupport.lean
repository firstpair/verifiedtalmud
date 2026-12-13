import VerifiedTalmud.Catalog

namespace Talmud.LevirSupport
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 5:4:2.
MODELING: Focus on Jeremiah’s post-hearing support comparison. Hold the earlier three-month arrangement separate. Include illness and going abroad as equivalent to flight here. -/

def liable (p : Person) (court fled ill abroad : Prop) := p=«rabbi-yirmeyah» ∧ court ∧ (fled ∨ ill ∨ abroad)

theorem gap (c f i a : Prop) : liable «rabbi-yirmeyah» c f i a ∧ ¬liable «rabbi-yirmeyah» c f False False ↔ c ∧ ¬f ∧ (i ∨ a) := by
  unfold liable at *
  grind

theorem swap (c f i a : Prop) : liable «rabbi-yirmeyah» c f i a ↔ liable «rabbi-yirmeyah» c f a i := by
  unfold liable at *
  grind

end Talmud.LevirSupport
