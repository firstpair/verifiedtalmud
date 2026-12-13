import VerifiedTalmud.Catalog

namespace Talmud.ShushanResponses
open Catalog

/- SOURCE: Megillah 11a:8.
MODELING: Rava matches the paired ascendancy of Mordecai and Esther and the rule of Haman to different civic responses. Apply both implications to a proposed single scene. -/

def reading (p : Person) (pair : Prop) (hamanRule : Prop) (joy : Prop) (perplexity : Prop) := p=rava ∧ (pair → joy) ∧ (hamanRule → perplexity)

theorem distinctScenes (pair : Prop) (hamanRule : Prop) (joy : Prop) (perplexity : Prop) : reading rava pair hamanRule joy perplexity → ¬(joy ∧ perplexity) → ¬(pair ∧ hamanRule) := by
  unfold reading at *
  grind

theorem identifyingTheSetting (pair : Prop) (hamanRule : Prop) (joy : Prop) (perplexity : Prop) : reading rava pair hamanRule joy perplexity → pair ∨ hamanRule → ¬perplexity → pair ∧ joy ∧ ¬hamanRule := by
  unfold reading at *
  grind

end Talmud.ShushanResponses
