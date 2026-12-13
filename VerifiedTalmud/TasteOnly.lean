import VerifiedTalmud.Catalog

namespace Talmud.TasteOnly
open Catalog

/- SOURCE: Chullin 108a:2–5.
MODELING: Abaye argues an exceptional prohibition would disregard taste. Rava challenges that premise through ordinary cooking. Make acceptance of the disputed bridge explicit. -/

def tasteOnly (p : Person) (exception : Prop) (disregard : Prop) (transfer : Prop) (bridge : Prop) := p=abaye ∧ ((bridge → exception → disregard) ∧ (¬exception → transfer))

theorem criterion (exception : Prop) (disregard : Prop) (transfer : Prop) (bridge : Prop) (h : tasteOnly abaye exception disregard transfer bridge) (d : ¬disregard) (b : bridge) : transfer := by
  unfold tasteOnly at *
  grind

theorem consequence (exception : Prop) (bridge : Prop) : tasteOnly abaye exception False False bridge ↔ exception ∧ ¬bridge := by
  unfold tasteOnly at *
  grind

end Talmud.TasteOnly
